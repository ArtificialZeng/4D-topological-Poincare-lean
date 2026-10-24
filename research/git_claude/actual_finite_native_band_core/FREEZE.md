# Freeze — CL-ACTUAL-FINITE-NATIVE-BAND-CORE

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- The command is in `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `002-TargetProbe`. Run `001-TargetProbe` failed: `loopCircle`
  needed `open DifferentialGeometry.Topology`.
- Only import: root's sealed `TargetCoreTarget` (`d08bf1215`). No new definitions.

## The target `finiteNativeBandCoreTarget`

Both clauses use a finite `κ`, `k : κ → Fin n`, `r s : κ → I` with `0 < r l < s l < 1`, and
`B = ⋃ l, range (nativeBand sign (k l) (r l) (s l))`.

**(1) Finite-band target-core clearing.** Root `d08bf1215` `targetCoreClearingTarget`, field for field, with the
final clause
`Disjoint (H 1 '' (⋃ j, chartMap (c j) '' val⁻¹' (f j '' D j))) (B ∩ chartMap i '' val⁻¹' closedBall z a)`.
There is ONE `ρ`, `v`, `h` and `H` for all bands.

**(2) Finite-band support cover.** My `06f377a51` statement with `B`:
- finite nested charts;
- outer images compact, in `U`, and boundary-disjoint;
- inner images covering `A ∩ B`;
- per band `l` and outer ball `j`, the full `cf1c23d39` `block_local` data.

The empty family is allowed. There is no localization, move, cover or interiority input.
