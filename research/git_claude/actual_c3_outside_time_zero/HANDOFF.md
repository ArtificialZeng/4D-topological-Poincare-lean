# HANDOFF: CL-RESUME-C3-OUTSIDE-TIME-ZERO

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_outside_time_zero/`. Not pushed.

## Commits

- ACK: `2795f1442`.
- Freeze: `9425df460`. Re-freeze under a unique module name: `fd9057a5f`. The source is byte-identical; see `FREEZE.md`.
- Proof: `3c3369bc3`.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_outside_time_zero/objects` to the committed `actual_child_core_native_germs` LEAN_PATH. This is exactly `environment/environment.json`.
- **Module names.** The modules are `C3OutsideTimeZeroTarget`, `C3OutsideTimeZeroReadout` and `C3OutsideTimeZeroImmersion`.
  - Do NOT use the first freeze's name `OutsideSeamTarget`. It belongs to the atlas library, and shadowing it causes an import cycle with runaway memory.
- **Imports and names.** `import C3OutsideTimeZeroImmersion` (which imports the readout), then use `Poincare4D.ActualC3OutsideTimeZero`:
  - `outsideSeamReadoutTarget_holds`: in the SAME old outside seam chart, the child side `d ≥ 0` is the original core at `(R - d) • eArg τ`. The parent side `d ≤ 0` is the original `thirdCoreTrack` at time `-d/normalRadius`, circle point `(circleCoordinate m).symm τ`.
  - `outsideSeamImmersionTarget_holds`: `g = lChartDiffeo outsideSeamIndex ∘ seamQ` is `ContMDiffAt`/`MDifferentiableAt` with injective `mfderiv` on `outsideBox`, and both original-piece equalities hold for the same `g`.
  - `zero_branch_track_zero_seam`: at `d = 0` the chart value is the actual `track_zero_seam` value.
  - Helpers: `seamQ_mem`, `fMap_seam`, `child_readout`, `parent_readout`, `seamQ_contDiff`, `seamP`, `fderiv_seamQ_injective`.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| C3OutsideTimeZeroTarget-001 (frozen) | 0 | df3518ed6f01 |
| C3OutsideTimeZeroReadout-001 | 0 | b2bb8cbee5a0 |
| C3OutsideTimeZeroImmersion-001 | 0 | 574aef82af15 |
| AuditC3OutsideTimeZero-001 (ALL30, std3, safety, 15 USES, SUPPLIED ×4) | 0 | e1dd973291be |

## Process note

- To diagnose the import cycle, I ran two control probes in my previous scope `actual_child_core_native_germs`.
- They were never committed there. They were moved byte-identically into `build/probes/cross_scope_from_child_core_native_germs/`, and that scope is clean again (`PROBE_PROVENANCE.md`).

## Boundary

- This covers the depth 1↔2 old outside seam chart on `|d| < 1/64`, `1/2 < τ < 1` only.
- Not claimed: a smooth original expanded-disk radial map across `d = 0` (the two original source speeds differ; that is root's). Also not claimed: local arcs/junctions, crossing, a whole-disk immersion, Whitney/DET, the theorem. The original theorem remains OPEN.
