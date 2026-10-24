# HANDOFF: CL-RESUME-C3-NATIVE-RADIUS-READOUT

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_native_radius_readout/`. Not pushed. This is work under the explicit human resume (integration `ff96e3dae`); the earlier pause boundary is lifted by the human.

## Commits

- ACK: `9c432d8d6`.
- Freeze: `4edf51c79`.
- Proof: the commit before this handoff.

## For consumers (root composition)

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_native_radius_readout/objects` to the `actual_c3_corner_formula` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import RadiusReadout`, then use `Poincare4D.ActualC3NativeRadiusReadout`:
  - `nativeRadiusReadoutTarget_holds`: the frozen type.
  - `readout_explicit T w hk hx`: with the named `readoutIndex T w hk` (the parent left-port CP3 disk chart of kink `j` in `ieFamily`) and `readoutShift T w = (center (j, false), 0)`.
  - `physical_norm_snd`, `chart_reads_track`, `mem_wSrc`: the bounds and the chart identity.

## Receipts

All receipts: Lean 4.35, zero warnings.

| receipt | exit | source |
|---|---|---|
| RadiusReadoutTarget-001 | 0 | 666feedea5f9 |
| RadiusReadout-001 | 0 | b58195cae7c8 |
| AuditRadiusReadout-001 (ALL23, std3, safety, SUPPLIED ×2) | 0 | b0e0110a264e |

## Specification note

The example rectangle fails the actual normal-radius bound at its corner (`257/2048 > 1/8`). The proved rectangle is `(1/16, 3/16) × (31/256, 33/256)`.

## Still OPEN

- The negative sign.
- The global source atlas and seam regularity.
- A smooth original parameter map.
- Whitney disks and DET.
- The full original theorem.
