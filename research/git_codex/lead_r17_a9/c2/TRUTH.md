# TRUTH — LEAD-R17-A9 continuation 2 (`c2`)

Audit timestamp: `2026-11-22T18:01:54Z`
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2`
Parent scope `…/lead_r17_a9` untouched (`git status --short` shows only `?? research/git_codex/lead_r17_a9/c2/`).

## Built Modules in `c2/source/` (12 modules, ALL exit 0)

Every `.lean` in `c2/source/` passed the mechanical audit:
- line count `≤ 300`
- zero forbidden tokens (`sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, `termination_by`, `_unsafe_rec`)
- official builds `≤ 2` (limit 3), `exit_code = 0`, `watchdog_kill = null`
- `source_sha256 == source_sha256_after == current sha256`, `olean_sha256 == current olean sha256`

| Module | Lines | Latest Receipt | Builds | Peak RSS (KB) | Key Built Declarations (`Poincare4D.A9Y`) |
|---|---:|---|---:|---:|---|
| `A9ZSupportMono` | 62 | `A9ZSupportMono-001.json` | 1 | 4471200 | `Row3GeometryR32.mono` (T0(a) PROVED) |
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

## Axiom Check (`dev/probe/AxiomCheck.lean`, exit 0)

All checked built declarations depend ONLY on `[propext, Classical.choice, Quot.sound]`:
- `Poincare4D.A9Y.Row3GeometryR32.mono`
- `Poincare4D.A9Y.joinSupportR2_closed`
- `Poincare4D.A9Y.joinSupport_subset_R2`
- `Poincare4D.A9Y.CollarPortParams.collarTrack_proper`
- `Poincare4D.A9Y.CollarPortParams.collarCore_proper`
- `Poincare4D.A9Y.CollarPortParams.collarTrack_zero`
- `Poincare4D.A9Y.CollarPortParams.collarTrack_fixed`

## Target Classification

- **T0(a)** (`Row3GeometryR32.mono`): **PROVED** (`A9ZSupportMono-001.json`).
- **T0(b)** (downstream support constraints): **DONE** (`c2/SUPPORT.md` — NOTHING downstream in R3.2, R3, or R3.1 constrains `B`).
- **T1** (`negativePinnedGeometryR2`): **NOT BUILT** (unified track/core built through `A9ZCollarCore`; remaining 10 zero-sorry modules moved cleanly to `c2/dev/unbuilt/` when the minute-115 time box closed).
- **T2** (`positivePinnedGeometryR2`): **NOT BUILT** (same unified construction for both signs; remaining 10 zero-sorry modules in `c2/dev/unbuilt/`).
- **T3** (`GENERAL.md`): **NOT WRITTEN** (explicitly gated on T1 and T2 being closed terms).
