# LANE_STATUS — LEAD-R16-AGY-A9 (`a9Target` through one-sided Row 3 rounding, Decision D6)

## 1. Verdict on Frozen `a9Target` under Decision D6

**Does frozen `a9Target` (`R4DStatements.lean:89–93`) mention the two-sided `CompressionNormalTube`?**
No. `CompressionNormalTube` lives only in `lead_gpl_native_original_rounded_compression_homotopy/source/GPLCompressionNormalTube.lean:23`.

**Does frozen `a9Target` (and `torusTransverseOnceTarget`) survive Decision D6 as frozen?**
**NO — PROVABLY REFUTED.** Even after abandoning two-sided `CompressionNormalTube` on `Complement Q`, frozen `Poincare4D.Thm51Rows34.R2.Row3Geometry Q` (`R34Row3R2.lean:57–71`) is **EMPTY** for every `LevelTree` `Q` with `Nonempty (PortIndex Q 1)` (in particular every `LowNonterminal Q 2`).

### Exact offending clause
In `Poincare4D.Thm51Rows34.R2.Row3Geometry` (`integration/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:57–71`):
- `charts : OrientedCharts FourSpace (Handle T)` (l. 58) — open 4D Euclidean charts `OpenPartialHomeomorph (Handle T) FourSpace`,
- `torus_eq : ∀ a p, (torus a p).val = distinguishedTorus T 2 1 one_le_two a.1 a.2 p` (l. 67),
- `torus_immersion : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1 charts) (torus a)` (l. 68),
- `torus_regular : ∀ a, (torus_immersion a).source.regular = univ` (l. 69).

### Proof of refutation (to be compiled in `A9ARefute.lean`)
1. Fix `a : PortIndex Q 1` and `w : S1`. By `row3Rim_exists_misses_attach` (`GPLRow3FaceRim.lean:148`) and `row3Rim_not_blockOutside` (`GPLRow3FaceRim.lean:37`), there exists `u : S1` such that `p := FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 (torusPatch (Q.sign 1 a.1 a.2) (u, w))` misses `outsideInclusion` and every outgoing `explicitAttachMap`.
2. In `NodeHandle Q 1 a.1 = CompactHandle (Q.kinkCount 1 a.1)`, `y := block (Q.sign 1 a.1) p` misses every child cap (`block_mem_cap_iff`), so `y ∈ interior (range (block (Q.sign 1 a.1)))` (`block_caps_cover`). By `row3LocalPatch_resident`, `row3FaceBand_open`, and invariance of domain on the closed inward cross `row3InwardStrip` (`‖z.1‖ ≤ 1`), `y` cannot lie in the open interior `ball 0 (outerRadius) × ball 0 normalRadius`. Since `p ∉ range correctedMark` (`block_outer`), `‖y.1‖ < outerRadius (Q.kinkCount 1 a.1)` and `‖y.2‖ = normalRadius`.
3. Under `nodeEmbedding Q 1 a.1 = cap (Q.sign 0 (rootVertex Q)) k (Q.kinkCount 1 a.1)` (`ActualFiniteCaps.lean:25`), `baseRescale` preserves `‖·.1‖ < outerRadius 0` and `‖·.2‖ = normalRadius`. By `finitePair_childPoint_mem_boundary` (invariance of domain on `finitePair`, as in `ActualSignedCoface.lean:211`), `x := (distinguishedTorus Q 2 1 one_le_two a.1 a.2 (u, w)).val = nodeBlock Q 1 a.1 p` lies in `∂(Handle Q)` (`‖x.1‖ = outerRadius (rootKinks Q) ∨ ‖x.2‖ = normalRadius`).
4. By invariance of domain on `Handle Q = closedBall 0 (outerRadius (rootKinks Q)) × closedBall 0 normalRadius`, **no** `OpenPartialHomeomorph (Handle Q) FourSpace` can contain `x` in its `.source`.
5. Yet `E.torus_immersion a`, `E.torus_regular a`, and `E.torus_eq a (u, w)` force `x ∈ E.charts.regular`, hence `x ∈ (E.charts.chart x).source` — contradiction.

### Consequences
- `IsEmpty (Row3Geometry Q)` whenever `Nonempty (PortIndex Q 1)` (in particular for all `LowNonterminal Q 2`).
- **`¬ Poincare4D.Thm51Rows34.R2.torusTransverseOnceTarget`** (unconditionally false).
- **`∀ Q (G : GeometricTower Q 2), BlockPin G → ¬ ∃ R E, RootChartsCompatible G.smoothStage E.charts ∧ (∀ a, Nonempty (NormalCrossings (E.core_immersion a))) ∧ Nonempty (Row3WhitneyDual R E)`** (refuting frozen `a9Target` unconditionally when paired with any pinned `GeometricTower Q 2`, which exists via `smoothStageTarget_holds_nov18` + `correctedCalibration` + `SpinesR3Assembly.finiteSpines`).
- Frozen `Poincare4D.Thm51Rows34.R2.torusCompressionBridgeTarget` is **vacuously true** (pathological: `Row3Geometry T` is empty when `PortIndex T 1` is nonempty, and every field of `Row3AlgebraicDualOutput R E` is quantified over empty `PortIndex T 1` otherwise). It must NOT be claimed as a genuine surgery theorem without repairing `Row3Geometry`.
- **Lead alert (downstream):** `ImmersedCleanCollar.torus_immersion` (`R34Row4R2.lean:182`) and `PortCollar.torus_immersion` (`R4DStatements.lean:300`) have the exact same `∂(Handle Q)` obstruction at depth 3.

### Smallest consumer-preserving repair (preserving all Row 4 consumers)
Do **not** change `Handle T`, `OrientedCharts`, `complementAmbient`, `RootChartsCompatible`, `Row3WhitneyDual`, `MovedCores`, `lemma31Target`, `towerNeighbourhoodTarget`, or `theorem41Strong_of`.
Change **only** `Row3Geometry.torus_eq` (`R34Row3R2.lean:67`) from the boundary torus `distinguishedTorus T 2 1 one_le_two a.1 a.2` (`‖z₁‖ = normalRadius`, on `∂(Handle T)`) to an explicit **inward-pushed torus** inside `row3InwardStripMap T a` at a fixed interior radius `r₀ ∈ (2/3, 1)` (e.g. `r₀ = 15/16`):
```lean
def inwardTorus (T : LevelTree) (r₀ : ℝ) (hr₀ : 0 < r₀ ∧ r₀ < 1) (a : PortIndex T 1) :
    C(S1 × S1, Complement T) :=
  (row3InwardStripMap T a).comp ⟨fun p => ⟨(r₀ • (p.1 : ℂ), (p.2 : ℂ)), ...⟩, ...⟩
```
Replace line 67 of `R34Row3R2.lean` by:
```lean
  torus_radius : ℝ
  torus_radius_mem : torus_radius ∈ Ioo (2 / 3 : ℝ) 1
  torus_eq : ∀ a p, torus a p = inwardTorus T torus_radius ⟨by linarith [torus_radius_mem.1], torus_radius_mem.2⟩ a p
```
Why this is the smallest non-weakening repair:
1. `inwardTorus` is radially isotopic inside `row3InwardStripMap T a` to `r2_torus T a` (`distinguishedTorus`), so surgery on `inwardTorus` produces a sphere homotopic in `Complement T` to `(R.compression a.1 a.2).sphere` — matching the **unchanged** `Row3WhitneyDual.from_compression` literally.
2. For `r₀ ∈ (2/3, 1)`, `inwardTorus` lies strictly inside `interiorRegion T 2 ⊆ interior (Handle T)` (inside `canonChart T 2 1 _ a.1` and `r2_rootChart T`), so both `E.charts` on `Handle T` and `GPL.Global.Problem.region` (`IsOpen region`, `region ⊆ range M.into`) apply natively without boundary obstructions.
3. By `LocalCylinder.localCylinder_norms_arm` (`lead_block_spine/source/LocalCylinder.lean:64`), `inwardTorus` at `r₀ ∈ (2/3, 1)` still crosses the connecting cylinder of `extendedCoreSet T a` transversely at a single interior point and misses `extendedCoreSet T b` (`b ≠ a`).
4. Zero downstream Row 4 consumers (`Row3WhitneyDual`, `lemma31Target`, `MovedCores`, `towerNeighbourhoodTarget`, `theorem41Strong_of`) read `E.torus_eq`.

---

## 2. Verified Proved Packets (Inventory)

| Packet / Module | Verified proved declarations |
|---|---|
| `lead_rows34_row3_r2/R3v2Transfer.lean` | `r2_secondMeridianNullTarget_holds`, `r2_lowSpinePi1Target_holds`, `r2_torusOffTarget_holds`, `r2_row3OutputTarget_holds` |
| `lead_gpl_native_joint_finite_isotopy/GPLGlobalResult.lean` | `globalDiskTransversality_holds : globalDiskTransversalityTarget` |
| `lead_gpl_native_original_compact_window_supply/GPLCompactWindowSupply.lean`, `GPLRow4CompressionWindows.lean` | `compactWindow_holds`, `compressionCoreWindows_holds`, `timeOneCompressionWindow_holds` |
| `lead_gpl_native_original_compression_seam_charts/` | `compressionChartAt`, `compressionMeridian`, `compressionMeridian_chart_smooth`, `row3Compression_torus_nativeRead`, `row3Compression_chart_conflict` |
| `lead_gpl_native_original_compression_cap_collar/` | `row3InwardStripMap`, `row3InwardStrip_embedding`, `row3InwardStrip_torus_read`, `row3CollaredCompression`, `row3CollaredCompressionHomotopy`, `row3CollaredCompression_rounding_read` |
| `lead_gpl_native_original_compression_outward_tube/GPLRow3OutwardTube.lean` | `row3Rim_exists_resident`, `row3Torus_exists_no_open_chart`, `row3CollaredTube_extension_impossible`, `row3NormalTube_isEmpty`, `row3CollaredNormalTube_isEmpty` |
| Unintegrated `codex-gpl-global/.../lead_gpl_native_original_one_sided_row3_rounding/` | `inwardPositive`, `row3InwardRoundingBand`, `row3InwardRounded`, `row3InwardRoundedHomotopy`, `row3InwardRoundedFromOriginal`, `row3InwardRounded_from_compression`, `inwardRoundingRead_smooth`, `inwardRoundingRead_rim_rank`, `row3InwardRounded_meridian` |
| `lead_row4_design/R4DAssembly.lean` | `pairing_of_whitneyPaired`, `Row3WhitneyDual.toOutput`, `theorem41Strong_of` |
| `lead_a2_nov18_smooth_stage/Nov18SmoothStageClosed.lean` | `smoothStageTarget_holds_nov18 : smoothStageTarget` |

---

## 3. Exact Chain from Proved Packets to Repaired `a9Target`

Each step below is either **PROVED**, **BUILT IN THIS SCOPE (T2/T3)**, or **OPEN** with its exact Lean name / proposed statement:

1. **Step 0 — Refutation of frozen `Row3Geometry` / `torusTransverseOnceTarget` / `a9Target`** *(THIS SCOPE: `A9ARefute`)*:
   - `A9A.row3Geometry_isEmpty_of_port : ∀ Q, Nonempty (PortIndex Q 1) → IsEmpty (Row3Geometry Q)`
   - `A9A.not_torusTransverseOnceTarget : ¬ torusTransverseOnceTarget`
   - `A9A.not_a9_of_tower : ∀ Q (G : GeometricTower Q 2), BlockPin G → ¬ ∃ R E, ...`
   - `A9A.not_a9Target_of_exists_tower : (∃ Q (G : GeometricTower Q 2), BlockPin G) → ¬ a9Target`

2. **Step 1 — Unfold the radius-7/8 cap fold + native rank-2 chart read + inward push (T2)** *(THIS SCOPE: `A9AUnfoldProfile`, `A9AUnfoldRead`, `A9AUnfoldCap`, `A9AUnfoldSphere`, `A9AUnfoldChartRank`)*:
   - Replace the folded radial collar `(1 - min (ρ - 3/4) (1 - ρ), 1)` on `ρ ∈ [3/4, 7/8]` with a `C^∞` non-folding loop `(unfoldR1 ρ, unfoldR2 ρ)` in `(0, 1] × [1, 5/4] ⊂ row3InwardStrip` agreeing with `(1, 1)` at `ρ = 3/4` and `(ρ, 1)` for `ρ ≥ 7/8`.
   - Unified `C^∞` read `unfoldedRoundingRead β δ b : ℝ × ℝ → ℂ × ℂ` matching `inwardRoundingRead` on `s ≤ 1/7` and the unfolded collar on `s ∈ [1/7, 1/3]`, with **verified rank two (`Function.Injective (fderiv ...)`) at EVERY `(θ, s)` with `s ≤ 1/3`** (across both `s = 0` and the cut-off `s = 1/7`, `ρ = 7/8`).
   - Exact global `C^∞` native-chart read `chartUnfoldedRead p β δ b = roundUnfoldedRead β δ b ∘ chartToRound p` on the stereographic `compressionChartAt p` atlas window, yielding verified rank two (`nativeChart_unfolded_smooth_and_rank_two`, `nativeChart_cutoff_rank_two`) across both `s = 0` and `ρ = 7/8`.
   - Linear relative homotopy in `(0, 1] × (0, 4/3]` composing with `row3InwardRoundedFromOriginal` (`row3UnfoldedRoundedFromInward`, `row3UnfoldedRoundedFromOriginal`, `row3UnfoldedRounded_from_compression`), preserving the original marks and torus side.
   - Radial inward push `inwardPushLinear r₀` (`r₀ ∈ (2/3, 1)`) keeping the same smooth rank-2 read (`pushedRoundingRead_rank_two`) and radially homotopic torus (`inwardTorus_homotopic_torus`).

3. **Step 2 — Repaired Row 3 geometry (`Row3GeometryInward`, `torusTransverseOnceTargetInward`)** *(OPEN geometric supplier; reduced in `A9AGlobalWindows` via `CompatibleInwardGeometryTarget`)*:
   Missing exact statements:
   - **`A9A.CompatibleRootChartsTarget`** *(OPEN)*: given `(Q, G, pin)`, produce `charts : OrientedCharts FourSpace (Handle Q)` with `RootChartsCompatible G.smoothStage charts` whose `regular` contains `interiorRegion Q 2` (and compatible with `canonChart` / `row3InwardStripMap` on `r₁ < 1`). *(Blocked upstream on smoothness of `ArbitraryFinite.finitePair` in `Handle Q` coordinates, noted in `lead_row4_design/SPEC.md` §1.1.)*
   - **`A9A.ExtendedCoreParamTarget`** *(OPEN)*: proper oriented rank-2 immersion `core : PortIndex Q 1 → C(Plane, Complement Q)` with `Subtype.val '' range (core a) = extendedCoreSet Q a`, `NormalCrossings (core_immersion a)`, transverse single intersection with `inwardTorus Q r₀ a`, and disjointness from `inwardTorus Q r₀ b` (`a ≠ b`). *(Original Row 3 r2 blocker: proper smooth plane parametrization of `coreDisk ∪ connecting` across the attaching circle seam.)*

4. **Step 3 — Smooth rank-2 cap interior regularization relative to the unfolded collar (`ρ ≤ 3/4`)** *(OPEN)*:
   - **`A9A.CapInteriorSmoothingTarget`** *(OPEN)*: replace the continuous `Classical.choose` cap interior `(R.compression a.1 a.2).cap ((4/3) • z)` on `‖z‖ ≤ 3/4` by a `C^∞` rank-2 immersed disk in `Complement Q ∩ interior (Handle Q)` matching the unfolded collar (`r₁(3/4)=1, r₂(3/4)=1`, or inward-pushed `r₀`) smoothly across `‖z‖ = 3/4`, homotopic rel `‖z‖ ≥ 3/4` in `Complement Q`.
   - Combined with Step 1 (T2) and Step 2, this produces a full `ImmersedSurface (coreAmbientInward E) (sphere₀ a)` with `source.regular = univ`, homotopic to `(R.compression a.1 a.2).sphere`, lying in `interior (Handle Q)`, with the two caps parallel copies off `E.core` except in pairs.

5. **Step 4 — Globalisation over finitely many GPL windows & simultaneous core transversality (T3)** *(REDUCED in `A9AGlobalWindows` using PROVED `compactWindow_holds` + `globalDiskTransversality_holds`)*:
   - Given `D : GPL.Global.Geometry (coreAmbientInward E)` (from a finite cover of the compact sphere image in `E.charts.regular` + standard metric on compact `Handle Q`) and a regular immersion `S` of the smoothed unfolded sphere `f` (Step 3), **`compactWindow_holds`** supplies a finite `Window D S` covering `univ : Set CylinderSphere` and a finite `Window D (E.core_immersion b)` covering the compact preimage `E.core b ⁻¹' L`.
   - Iterating `globalDiskTransversality_holds` finitely many times over all `b : PortIndex Q 1` (each step keeping already-transverse intersections fixed in `fixedSet` / small enough to preserve prior `FiniteIntersections`, using `GPL` stability or one combined `Problem` per `(a, b)` with disjoint cap supports!) yields a single sphere `sphere a` homotopic to `(R.compression a.1 a.2).sphere` with `FiniteIntersections` against EVERY `E.core_immersion b`.
   - Missing exact GPL bridge statement: **`A9A.SimultaneousCoreTransversalityTarget`** (or multi-target stability of `FiniteIntersections` across `PortIndex Q 1` iterations, plus putting the torus side in `fixedSet` with `prepared` from `E.single` / `E.other_core`).

6. **Step 5 — Parallel-cap Whitney pairing & dual-cap nullhomotopy** *(OPEN; algebra ALREADY PROVED in `R4DAssembly.pairing_of_whitneyPaired`)*:
   - **`A9A.ParallelCapWhitneyPairingTarget`** *(OPEN)*: construct the two pushed-off parallel copies of the smoothed cap (at phases `β` and `β · e^{±2πiε}` along the normal bundle of the cap, using the torus side's single intersection with `E.core a` as the distinguished point `point a a = some i₀`, `point a b = none` for `a ≠ b`) so that every cap intersection with `E.core b` occurs in an opposite-sign pair `(z, 0), (z, 1)` whose Whitney loop is freely homotopic to the dual generator `w ↦ τ(1, w)`, hence nullhomotopic via `R.dualCap a.1 a.2` (`R34Row3.lean:221–222`), supplying `Row3WhitneyDual`!
   - Combined with `R4DAssembly.Row3WhitneyDual.toOutput` (PROVED), this discharges both repaired `torusCompressionBridgeTarget` and repaired `a9Target`!
