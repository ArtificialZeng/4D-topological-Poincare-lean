# LEAD-CX-HOLE-C handoff

Status: **PARTIAL**. Frozen (C′) and the original theorem remain INCOMPLETE.

The stopping blocker is the missing producer of `HoleCLevelCriterion` for the actual quotient factor. The exact gate `build/AuditIdealHoleC-001.json` exits **1** at the missing `Poincare4D.IdealDesign.idealHoleC_holds`. The source `IdealHoleC.lean` supplies only `holeC_pair_of_levelCriterion`, with the full six-obligation hypothesis retained. Do not relabel it as a solution of the frozen target.

The other 12 official receipts in `build/` (one pre-existing `HoleCharts` receipt and 11 new successes) all exit **0**. `AuditHoleCInfrastructure-001` checks all 108 mathematical constants from 11 modules and the actual supplier dependencies, including `relLevelPair_holds`.

See [REPORT.md](REPORT.md) for the precise proved statements, all receipts, all failed probes, and the seven remaining proof steps. The last error and diagnosis are quoted above. API/elaboration probe failures were fixed; the unresolved issue is the mathematical assembly of the common charts and fibre estimates, not an environment problem.

## Resume points

- Use `Poincare4D.IdealDesign.exists_holeCFactor` from `HoleCQuotient.lean`; all new mathematical declarations are in `Poincare4D.IdealDesign`.
- `holeCModel_small_mod` and `holeCModel_small_face` supply the two deep-tube bounds at arbitrary positive tolerances.
- `exists_holeCParam_modulus` supplies the compact-window ratio bound.
- `exists_holeCLevelChart`, `finite_holeCLevelIdx`, and `holeCFactor_radial_fibre` are separate ingredients; they have not been combined into a finite family satisfying `HoleCLevelCriterion`.
- `holeRay_mem_interior_closedHole`, `holeCParam_mem_interior_image`, and `holeCParam_notMem_image` address the frontier geometry pointwise.
- The exact gate is strict and must remain failing until the exact theorem exists and consumes the level-pair supplier through the owned declarations.

## Failed-build counters

| Module | Official failures | Probe failures |
|---|---:|---:|
| `AuditHoleCInfrastructure` | 0 | 0 |
| `AuditIdealHoleC` | 1 | 0 |
| `HoleCContinuity` | 0 | 2 |
| `HoleCFibres` | 0 | 0 |
| `HoleCFrontier` | 0 | 1 |
| `HoleCGeometry` | 0 | 1 |
| `HoleCIndex` | 0 | 0 |
| `HoleCModel` | 0 | 1 |
| `HoleCQuotient` | 0 | 1 |
| `HoleCSmallness` | 0 | 3 |
| `HoleCWindows` | 0 | 0 |
| `HoleCharts` | 0 | 0 |
| `IdealHoleC` | 0 | 0 |
| `Imp` | 0 | 0 |

No 3-official or 15-probe strike cap was exhausted. No killed job occurred. Run 009 of `HoleCSmallness` is included in its failure count even though it was a missing in-progress local dependency.

## File integrity

`SHA256SUMS` gives the SHA-256 of every file created in this run, including this handoff, the report, probe sources/archives/objects, and all official snapshots/logs/receipts/objects. It excludes only `SHA256SUMS` itself to avoid self-reference. No pre-existing file was changed. The supplied `HoleCharts.lean` remains byte-for-byte equal to the source hash in its existing receipt.

Final source-file hashes:

| File | SHA-256 |
|---|---|
| `source/AuditHoleCInfrastructure.lean` | `5ef4a719d68eefe49b03a0d886bc8db49496d033bc441be5903d1686415c4b7d` |
| `source/AuditIdealHoleC.lean` | `c2ac376a9b448e305e5bf0d1d5fe76f9b38d0195127c6d76dda384bcdb420b51` |
| `source/HoleCContinuity.lean` | `64fa2f6ad6632fbe808ddc23e846a206015da7adefed006e929694def77f7b4b` |
| `source/HoleCFibres.lean` | `c1a26ad6877b776ee2ac1a42cc301201e113196a156c181e2206cf39ac62b919` |
| `source/HoleCFrontier.lean` | `433e1132cfdafbc6d93177b0b55bbe81bc6f7963341acefa66bd1e7d11c87c2c` |
| `source/HoleCGeometry.lean` | `083ca722040d5e051736d7011ae9a847af2564bea96bc467ca726288b712b769` |
| `source/HoleCIndex.lean` | `ed741b0c42cce6e2a14c9f8d77ef30680f696e2b5c0f37d3312d0f8283ea8760` |
| `source/HoleCModel.lean` | `b65dc01e201c2f1c97a5a7d841c61e67f09441a14ee1b0b27bc87adebb172150` |
| `source/HoleCQuotient.lean` | `30f08cc21ab48cacf8e0f66715e99462410ee5ce2a32ad39200ba77ccafe01c7` |
| `source/HoleCSmallness.lean` | `06ff52072c185893516e11d78b1c6f8bad03d931fb813c6a1e08a32c1c5761f6` |
| `source/HoleCWindows.lean` | `d6c9c688753eec99db7d061959ede460574be7006befcdeee6188a6928204f23` |
| `source/IdealHoleC.lean` | `6e83d2ca40de0bd6638af8db0166399e4d6ae9d6dbca2daf3d1ca204bcf5e0c5` |
| `REPORT.md` | `5e497b2b2f26719affb80b27a0ad3312003795715ee62a7c6a7a1a930b96e9c2` |
