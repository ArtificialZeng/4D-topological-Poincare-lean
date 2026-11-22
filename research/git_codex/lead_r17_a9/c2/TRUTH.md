# TRUTH — LEAD-R17-A9 continuations 2 & 3 (`c2`)

Audit timestamp: `2026-11-22T19:01:26Z`
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2`
Parent scope `…/lead_r17_a9` untouched (`git status --short research/git_codex/lead_r17_a9` shows only changes inside `c2/`).

## Built Modules in `c2/source/` (22 modules: 12 from c2 untouched + 10 tail modules built in c3, ALL exit 0)

Every `.lean` in `c2/source/` passed the mechanical audit (`0` errors) and the constant-walking meta audit (`dev/probe/ConstAudit.lean`, run `003-ConstAudit`, exit 0):
- line count `≤ 300` for all 22 modules; `c2/dev/unbuilt/` is empty (`[]`)
- zero forbidden tokens (`sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, `termination_by`, `_unsafe_rec`)
- official builds `≤ 2` (limit 3; all 10 c3 tail modules built on build `001`), `exit_code = 0`, `watchdog_kill = null`
- `source_sha256 == source_sha256_after == current sha256`, `olean_sha256 == current olean sha256`
- all 12 c2 modules (`A9ZSupportMono`..`A9ZCollarCore`) unmodified (same receipts and SHA-256 hashes as end of c2)

### Pre-existing c2 modules (12 modules, unmodified)

| Module | Lines | Latest Receipt | Builds | Peak RSS (KB) | Key Built Declarations (`Poincare4D.A9Y`) |
|---|---:|---|---:|---:|---|
| `A9ZSupportMono` | 62 | `A9ZSupportMono-001.json` | 1 | 4471200 | `Row3GeometryR32.mono` |
| `A9ZSupportR2` | 287 | `A9ZSupportR2-001.json` | 1 | 4581296 | `joinSupportR2`, `joinSupportR2_closed`, `joinSupport_subset_R2`, `chi1`, `chi2`, `profU2`, `profU3`, `collarDepthProf` |
| `A9ZProfilesR2` | 204 | `A9ZProfilesR2-001.json` | 1 | 4581680 | `collarScaleProf`, `collarHeightProf`, `s1Prof`, `s2Prof` |
| `A9ZLocalArcMath` | 288 | `A9ZLocalArcMath-002.json` | 2 | 4651280 | `localS`, `localSigma`, `localTheta`, `localArcScaled`, exact `HasDerivAt`, `collarRadii_local_bounds`, `localArcScaled_mem_closedCrossSet` |
| `A9ZConeMath` | 277 | `A9ZConeMath-002.json` | 2 | 4582672 | `scaleNorm`, `jDisk_scaleNorm_diskSource`, `patchCoord_jDisk_scaleNorm_jLocal`, `jDisk_scaleNorm_jOut`, `scaleNorm_jPolar_inj`, `scaleNorm_jPolar_rank` |
| `A9ZLocalArcRank` | 289 | `A9ZLocalArcRank-002.json` | 2 | 4594208 | `localArcR1`, `localArcR2`, `localArcCoreMap`, `localArcCoreMap_norms`, `localArcCoreMap_contDiffAt`, `localArcRadii_rank`, `localArcRadii_inj` |
| `A9ZCollarCoreDef` | 234 | `A9ZCollarCoreDef-002.json` | 2 | 4576272 | `portSeamIdx`, `CollarPortParams`, `collarPortParams`, `η_cone`, `D₀`, `dParam`, `sParam`, `s1Param`, `s2Param`, `outsidePoint`, `outsidePiece`, `conePiece`, `localPiece` |
| `A9ZCollarCyl` | 300 | `A9ZCollarCyl-001.json` | 1 | 4606000 | `outsidePoint_coords`, `conePiece_eq_outsidePiece`, `conePiece_eq_localPiece`, `collarCylRaw`, `collarCylRaw_zero_eq_one`, `continuous_collarCylRaw` |
| `A9ZFirstHalf` | 241 | `A9ZFirstHalf-001.json` | 1 | 4750992 | `localArc_zero_polar`, `firstHalfLocal`, `firstHalfLocal_props` |
| `A9ZCollarTrack` | 298 | `A9ZCollarTrack-001.json` | 1 | 4633568 | `outsidePiece_zero_eq_extended`, `collarCylRaw_zero_outside`, `collarCylRaw_zero_local`, `collarCylRaw_u1`, `collarCylRaw_u0_mem_lower`, `collarCylRaw_pos_off_lower` |
| `A9ZCollarFullTrack` | 239 | `A9ZCollarFullTrack-001.json` | 1 | 4605488 | `fullTrackRaw`, endpoints/lower-spine properties, `continuous_fullTrackRaw` |
| `A9ZCollarCore` | 160 | `A9ZCollarCore-001.json` | 1 | 4546848 | `collarCylinderTrack`, `collarTrack`, `collarCore`, `collarTrack_proper`, `collarCore_proper`, `collarTrack_zero`, `collarTrack_one`, `collarTrack_fixed`, `collarCore_disk`, `collarCore_cylinder` |

### Continuation 3 tail modules (10 of 10 built, ALL build `001`, exit 0)

| Module | Lines | Latest Receipt | Builds | Peak RSS (KB) | Key Built Declarations (`Poincare4D.A9Y`) |
|---|---:|---|---:|---:|---|
| `A9ZCollarSeam` | 277 | `A9ZCollarSeam-001.json` | 1 | 4621408 | `collarCore_eq_cylRaw`, `collarCore_eq_cylRaw_fract`, `hΓ_per_int`, `collarCore_eq_seamGamma` |
| `A9ZCollarRegularCore` | 260 | `A9ZCollarRegularCore-001.json` | 1 | 4610912 | `regular_and_off_via_polar`, `polar_norm_phase`, `regular_on_seam_annulus`, `regular_on_cone` |
| `A9ZCollarRegular` | 298 | `A9ZCollarRegular-001.json` | 1 | 4659392 | `outsideBase_norm_lt`, `collarCore_stageRegular_and_off_boundary`, `collarCore_off_boundary`, `collarCoreImmersion` |
| `A9ZCollarInjBounds` | 283 | `A9ZCollarInjBounds-001.json` | 1 | 4700944 | `gammaX_strictAntiOn`, `jOut_re_bounds`, `jPolar_re_upper`, `jPolar_re_lower_tiny`, `localArcR_upper_away`, `collarCylRaw_interior_iff` |
| `A9ZCollarInjPairs` | 248 | `A9ZCollarInjPairs-001.json` | 1 | 4486032 | `collarCyl_cone_same`, `collarCyl_loc_same`, `collarCyl_out_same`, `collarCyl_cone_diff`, `collarCyl_loc_ne_out`, `collarCyl_cone_ne_away` |
| `A9ZCollarInjective` | 238 | `A9ZCollarInjective-001.json` | 1 | 4606096 | `collarCylRaw_strict_inj`, `collarCore_noExteriorDoublePoints`, `collarCore_normalCrossings` |
| `A9ZCollarTorusUnique` | 284 | `A9ZCollarTorusUnique-001.json` | 1 | 4662352 | `torus_contact_params`, `collarCore_torus_unique` |
| `A9ZCollarTorus` | 224 | `A9ZCollarTorus-001.json` | 1 | 4589920 | `collarCore_transverseSingle` |
| `A9ZInhabitantsR2` | 70 | `A9ZInhabitantsR2-001.json` | 1 | 4489984 | `unaryCollarGeometryR2`, **`negativePinnedGeometryR2`**, **`positivePinnedGeometryR2`** |
| `A9ZAudit` | 30 | `A9ZAudit-001.json` | 1 | 4491120 | Frozen-type `#check` + `#print axioms` for `Row3GeometryR32.mono`, `joinSupportR2`, `negativePinnedGeometryR2`, `positivePinnedGeometryR2` |

## Constant-Walking Meta Audit & Axiom Closure (`dev/probe/ConstAudit.lean`, run `003-ConstAudit`, exit 0)

- Jointly imported **all 22 `A9Z*` modules** under `c2/environment/environment.json`: **exit 0** (no name/instance clashes).
- Walked every constant in `env.header.moduleData` across all 22 `A9Z*` modules: **`CHECKED_A9Z_MODULES=22 CHECKED_CONSTANTS=534 VIOLATIONS=0`** (zero constants ending in `_unsafe_rec`, zero `isUnsafe`, zero non-`.safe` / `partial` defs, zero `implemented_by`, zero custom axioms).
- Axiom closure (`Lean.collectAxioms` + `A9ZAudit-001.json`): strictly `[propext, Classical.choice, Quot.sound]` for `Row3GeometryR32.mono`, `joinSupportR2`, `joinSupportR2_closed`, `joinSupport_subset_R2`, `unaryCollarGeometryR2`, `negativePinnedGeometryR2`, and `positivePinnedGeometryR2`.

## Target Classification (Continuation 3)

- **T1 (the tail)**: **PROVED** — 10/10 tail modules moved from `dev/unbuilt/` to `source/` and officially built exit 0 (`A9ZCollarSeam-001.json` through `A9ZAudit-001.json`).
- **T2 (two closed gate roots)**: **PROVED** (`open leaves: 2 → 0`):
  - `Poincare4D.A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2` (`A9ZInhabitantsR2-001.json`, closed term).
  - `Poincare4D.A9Y.positivePinnedGeometryR2 : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2` (`A9ZInhabitantsR2-001.json`, closed term).
- **T3 (`GENERAL.md`)**: **DONE** (`c2/GENERAL.md`).
