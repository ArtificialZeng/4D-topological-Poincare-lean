# Frontier #2 `04H_ThinF` Report — Unconditional Thinned `S.F'` Framings (`OuterCollarMatchesTwistedModel` & `Stage3FramingPushoutTubes`)

**Date**: 2026-12-06  
**Owner**: AGY #29  
**Status**: **COMPLETE — COMPILED (0 ERRORS, 0 WARNINGS), HYGIENE-CLEAN, AND ROOT-GATED (5/5 ROOTS)**

---

## 1. Executive Summary

Two clean, modular, 0-`sorry` Lean 4.35.0 modules unconditionally discharge Ingredient A of Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`), upgrading `04G`'s smooth twisted outer collars (`SwarmW04GWholeFamily`) into core-preserving thinned `S.F'` framings with **BOTH** `Stage3FramingPushoutTubes` (including inner-half avoidance `{‖p.1.1.1‖ ≤ 1/2}`) **AND** `OuterCollarMatchesTwistedModel`:

1. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D.lean`** (2,713 lines; 11 MB `.olean`)
   - Defines the minimal decoupled outer-collar interface `SwarmW04HCollarData A` with direct constructor `SwarmW04HCollarData.ofWholeFamily` from `04G`'s `SwarmW04GWholeFamily A`.
   - Proves `swarmW04H_exists_polarReframedFamily`: constructs the Step-1 polar-reframed Casson family `SwarmW04HPolarReframedFamily col` aligning each strip's normal framing to the exact norm-preserving polar frame `close2PolarFrame (!side)` on compact convex strip rectangles `C_disc` while keeping `(A_polar.F i).core = (A.F i).core`, `discCoreMap4D (A_polar.F i) = discCoreMap4D (A.F i)`, and `A_polar.G = A.G` verbatim.
2. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean`** (1,954 lines; 6.3 MB `.olean`)
   - Proves **`swarmW04H_thinF_exists_reframedFamily`**: applies Step-2 smooth radial normal thinning (`normalThinMap4D (boostRadialThinProfile (c i) (δ_bdy i))`) to `A_polar`, choosing `c i, δ_bdy i` below all Voronoi, outer-collar, twisted-pullback (`δ_tw`), inner-half (`δ_in`), and double-point separation (`δ_sep`) margins, keeping `(A_final.F i).core = (A.F i).core` pointwise verbatim and `A_final.G = A.G`.
   - Exports **`Poincare4DModern.Core.swarmW04H_thinF_charts_and_pushTubes`**: standalone master theorem discharging **BOTH** `Nonempty S.Stage3FramingPushoutTubes` **AND** `S.OuterCollarMatchesTwistedModel` for ANY `Stage3CleanDualOutput` matching `R.A_final.F`, `col.outerCollar`, `R.movingDisc`, and `R.movingPatch` up to `e : S.κ ≃ col.D.κ`.
   - Exports zero-transport concrete builder **`swarmW04H_thinF_buildStage3`**, **`swarmW04H_thinF_buildStage3_charts_and_pushTubes`**, **`swarmW04H_thinF_exists_stage3_of_collar`**, and the direct `04G` adapter **`swarmW04H_thinF_exists_collarData_of_wholeFamily`** (supporting any per-pair positive radius cap `r_cap : F.D.κ → ℝ`).

All 29 frozen files, all `04E*`/`04F*`/`04G*`/`04H1*`/`05*..10*`/`Close*`/`SwarmTorus*`/`OAI_Swarm*` files, and `sources/` were kept **100% untouched** (`git diff --name-only` empty). Neither module imports `Close2_02`, `Close2_03B`, `Close2_03C`, or `04H1`, keeping the import cone minimal and completely collision-free.

> **Mathematical note on 2-step polar reframing + radial thinning**: Pure radial thinning (`04E1`'s `swarmW04EThinDisc` / `normalThinMap4D`) alone cannot guarantee exact outer-collar box invariance (`hK_in_collar` and `hΩ_avoid_collar` across `{‖u‖ = 1}`) when `A.F`'s raw normal framing skews across the collar boundary. Performing Step-1 core-preserving local polar alignment (`PolarPatches4D`) followed by Step-2 smooth radial thinning (`TwistedCharts4D`) preserves `(S.F' i).core = (A.F i).core` and `discCoreMap4D` verbatim while achieving exact collar-box invariance, inner-half avoidance, Voronoi pushout tubes, and all five `OuterCollarMatchesTwistedModel` clauses simultaneously.

---

## 2. Module Architecture

### Part 1: `BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D.lean`

| Section | Lines | Key Declarations | Mathematical Role |
| :--- | :--- | :--- | :--- |
| **Section 1: Euclidean Sheet Rectangles & Centered Patch Reframing** | 38–700 | `swarmW04H_sheetF_proj_rect`, `swarmW04H_sheetG_proj_rect`, `swarmW04H_exists_enlarged_convex_rect`, `swarmW04H_exists_local_normal_patch_reframe_centered` | Computes exact rectangular projections of `close2OuterCollarBox ∩ close2SheetF` / `close2SheetG` and constructs centered `C^∞` local normal-bundle patch reframings. |
| **Section 2: Collar Interface & Exact Preimage Decomposition** | 702–1199 | `SwarmW04HCollarData`, `SwarmW04HCollarData.ofWholeFamily`, `swarmW04HStripDiffeo`, `swarmW04HStripOpenBox`, `swarmW04H_finite_arcs_on_disc`, `swarmW04H_core_in_collar_iff` | Decoupled smooth twisted outer-collar interface wired directly to `04G`'s `SwarmW04GWholeFamily`, proving pairwise-disjoint strip boxes, finiteness of arcs per disc, and exact core-in-collar characterization. |
| **Section 3: Per-Strip Polar Normal Patches & `A_polar`** | 1201–2713 | `SwarmW04HStripPatch`, `swarmW04H_exists_stripPatch`, `SwarmW04HPolarReframedFamily`, `swarmW04H_exists_polarReframedFamily` | Builds per-strip polar normal patches matching `col.collarExt k ∘ close2PolarFrame (!side)` on `C_disc` and assembles `A_polar` globally via `A.reframeFramings`, preserving `(A_polar.F i).core = (A.F i).core`, `discCoreMap4D`, and `A_polar.G = A.G`. |

### Part 2: `BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean`

| Section | Lines | Key Declarations | Mathematical Role |
| :--- | :--- | :--- | :--- |
| **Section 1: Twisted Handle Coordinates & Monotonicity** | 47–189 | `swarmW04HThinFTwH`, `swarmW04H_thinF_isOpen_twH_collarDomain`, `swarmW04H_thinF_boostRadialThinProfile_mono`, `swarmW04H_thinF_boostTubeRadius_mono` | Open-embedding geometry of `twistedWhitneyCollarDomain` into `close2CollarDomain` and joint monotonicity of `boostRadialThinProfile` / `boostTubeRadius` in `(c, δ)`. |
| **Section 2: Collar Geometry Lemmas** | 191–318 | `swarmW04HThinFCollarPreimageBase`, `swarmW04H_thinF_collarExt_doublePoint`, `swarmW04H_thinF_isOpen_twistedCollarImg`, `swarmW04H_thinF_collarPreimageBase_compact_and_open` | Exact double-point image in `col.collarExt`, openness of twisted collar images in `M`, and compactness of collar core preimages inside `OpenD2`. |
| **Section 3: Step-2 Radially Thinned Family `A_final`** | 320–1054 | `SwarmW04HThinFReframedFamily`, `SwarmW04HThinFReframedFamily.movingData`, `swarmW04H_thinF_exists_reframedFamily` | Builds Voronoi neighborhoods `U_vor`, invokes `exists_boundary_collar_tube_params_Boost` twice, shrinks `c i, δ_bdy i` below `1/60000`, `δ_tw`, `δ_in`, `δ_sep/2`, and constructs `A_final`, open `movingPatch k`, injective `moving_inj k`, `hloc_collar`, and `havoids_inner`. |
| **Section 4: Master Export & Zero-Transport Stage 3 Builder** | 1056–1589 | `swarmW04H_thinF_charts_and_pushTubes`, `swarmW04H_thinF_buildStage3`, `swarmW04H_thinF_buildStage3_charts_and_pushTubes`, `swarmW04H_thinF_exists_stage3_of_collar` | Discharges `Nonempty S.Stage3FramingPushoutTubes` (via `exists_stage3FramingPushoutTubes_of_thinned_Boost`) and all 5 fields of `S.OuterCollarMatchesTwistedModel`; provides zero-transport `Stage3CleanDualOutput` assembly preserving `.framing`, `.core`, `.extMap`, `.collarMap` definitionally (`rfl`). |
| **Section 5: Direct `04G` Whole-Family Adapter** | 1591–1954 | `swarmW04H_thinF_exists_collarData_of_wholeFamily` | Constructs `col : SwarmW04HCollarData A` and `Nonempty (SwarmW04HThinFReframedFamily col)` directly from `04G`'s `SwarmW04GWholeFamily A` with any per-pair positive radius cap `r_cap`. |

---

## 3. File Hashes, Sizes, Build & Hygiene Verification

### File Stats & SHA-256 Hashes
- **Part 1 Source**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D.lean`
  - **Lines / Size**: `2713` lines / `167K`
  - **SHA-256**: `10be71e59c8c6b579cf6f413c26aca8af1586fce2b230579e7beb7939f186024`
- **Part 1 `.olean`**: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D.olean`
  - **Size**: `11M`
  - **SHA-256**: `d6a747a4118c051883d1295e20938402b50536716be90412a78babbcc9d21ac3`
- **Part 2 Source**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean`
  - **Lines / Size**: `1954` lines / `117K`
  - **SHA-256**: `7c3e6e451fa47f1157f4cce675710f1c458717169a4a73b57f2bbe852d999a41`
- **Part 2 `.olean`**: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.olean`
  - **Size**: `6.3M`
  - **SHA-256**: `fca2bd7f0dd965e18c23fc68b11d0431a90b3eb7a8b04f722b292fd19a7a05ae`

### Single-Target Build Commands & Results
```bash
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D
```
- **Exit code**: `0` (`Build completed successfully (3729 jobs)` and `Build completed successfully (3730 jobs)`)
- **File-local errors**: `0` (both files)
- **File-local warnings**: `0` (both files)
- **Hygiene regex `\b(sorry|admit|axiom|instance)\b`**: `0` matches (both files)

### `#print axioms` Output (All 13 Audited Exports)
```text
'Poincare4DModern.Core.swarmW04H_sheetF_proj_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_sheetG_proj_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_core_in_collar_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_exists_stripPatch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_exists_polarReframedFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_boostRadialThinProfile_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_boostTubeRadius_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_exists_reframedFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_charts_and_pushTubes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_buildStage3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_buildStage3_charts_and_pushTubes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_exists_stage3_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.swarmW04H_thinF_exists_collarData_of_wholeFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Rooted Gate Outputs (`coord_lead/tools/gate_file.sh`, 5/5 PASSED)

### Gate 1: `Poincare4DModern.Core.swarmW04H_exists_polarReframedFamily`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D.lean 14:20:27Z sha256=10be71e59c8c6b579cf6f413c26aca8af1586fce2b230579e7beb7939f186024
WALK root=Poincare4DModern.Core.swarmW04H_exists_polarReframedFamily visited=51426
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 14:20:44Z
```

### Gate 2: `Poincare4DModern.Core.swarmW04H_thinF_charts_and_pushTubes`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean 14:20:27Z sha256=7c3e6e451fa47f1157f4cce675710f1c458717169a4a73b57f2bbe852d999a41
WALK root=Poincare4DModern.Core.swarmW04H_thinF_charts_and_pushTubes visited=49920
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 14:20:38Z
```

### Gate 3: `Poincare4DModern.Core.swarmW04H_thinF_exists_reframedFamily`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean 14:21:44Z sha256=7c3e6e451fa47f1157f4cce675710f1c458717169a4a73b57f2bbe852d999a41
WALK root=Poincare4DModern.Core.swarmW04H_thinF_exists_reframedFamily visited=51569
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 14:21:54Z
```

### Gate 4: `Poincare4DModern.Core.swarmW04H_thinF_exists_stage3_of_collar`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean 14:20:27Z sha256=7c3e6e451fa47f1157f4cce675710f1c458717169a4a73b57f2bbe852d999a41
WALK root=Poincare4DModern.Core.swarmW04H_thinF_exists_stage3_of_collar visited=51880
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 14:20:39Z
```

### Gate 5: `Poincare4DModern.Core.swarmW04H_thinF_exists_collarData_of_wholeFamily`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D.lean 14:20:27Z sha256=7c3e6e451fa47f1157f4cce675710f1c458717169a4a73b57f2bbe852d999a41
WALK root=Poincare4DModern.Core.swarmW04H_thinF_exists_collarData_of_wholeFamily visited=51709
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 14:20:39Z
```

---

## 5. Direct Plug-In Guide for `04H_Stage3Package4D` / `09C` / `10_DirectSeal`

Given `F : SwarmW04GWholeFamily A` (`04G`) and AGY #30's band-tubed Whitney discs `Wd` over outer collars built with `r_e k < F.ρ_c k / 4` and `r_e k < F.D.stripMargin k side / 2`:

1. Package the outer collars into `col : SwarmW04HCollarData A` via `SwarmW04HCollarData.ofWholeFamily` (or build them directly from `F` with `swarmW04H_thinF_exists_collarData_of_wholeFamily F r_cap hr_cap`).
2. Obtain `⟨R⟩ := swarmW04H_thinF_exists_reframedFamily col`.
3. Assemble `S := swarmW04H_thinF_buildStage3 col R Wd hsmall hlf hbij hdo hdf`.
   - **Definitional equalities (`rfl`)**: `S.κ = col.D.κ`, `S.F' = R.A_final.F`, `S.G' = R.A_final.G`, `(S.outerCollar k).collarMap = (col.outerCollar k).collarMap`, `(S.whitney k).framing = (Wd k).framing`, `(S.whitney k).core = (Wd k).core`, `(S.whitney k).extMap = (Wd k).extMap`, `S.movingDisc = R.movingDisc`, `S.movingPatch = R.movingPatch`.
   - **Core preservation**: `∀ i, (S.F' i).core = (A.F i).core` (`R.core_eq`), `∀ i, discCoreMap4D (S.F' i) = discCoreMap4D (A.F i)` (`R.coreMap_eq`), `S.G' = A.G` (`R.G_eq`).
4. Discharge both remaining Stage-3 framing obligations in one line:
   ```lean
   obtain ⟨⟨pushTubes⟩, charts⟩ :=
     swarmW04H_thinF_buildStage3_charts_and_pushTubes col R Wd hsmall hlf hbij hdo hdf
   ```
   (Or, for any separately assembled `S` matching `R` up to `e : S.κ ≃ col.D.κ`, invoke `swarmW04H_thinF_charts_and_pushTubes R S e hF'_eq hCol_eq hMD_eq hMP_eq` directly.)
