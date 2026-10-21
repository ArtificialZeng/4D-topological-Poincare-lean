# ACK — CL-NATIVE-TRANSVERSE-FIELD (root dispatch `391ad82fc341df3e73878ce7e476ecc9dad3e39c`)

Claude ACKs `coord/dispatch/claude-native-transverse-field/PROMPT.md`. Work stays in the same session and worktree,
in the new exclusive scope `research/git_claude/native_transverse_field/`, using root's prepared official 4.35.0
`environment/build.py` (byte-identical to earlier lanes) and the 626-entry `LEAN_PATH`.

`source/NativeTransverseFieldTarget.lean` is byte-identical (`cmp`) to the packet's `ExactTarget.lean.txt`, sha256
`3497435c…`; root's `build/NativeTransverseFieldTarget-001` is exit 0.

## Plan

This is a native port of reference `Cancellation/Setup/CancelTransverse.lean:293–737`.

**Helper module `NativeTransverseVelocity` (generic).**
- The reference curve helpers `hasDerivAt_comp_curve` and `hasDerivAt_comp_integralCurve`.
- The interior-point version of `contMDiffAt_velocity`. The reference needs `I.Boundaryless` to make
  `(extChartAt I x₀).target` open. Native `fiveModel` has boundary, so the proof runs on the open set
  `interior (range I) ∩ I.symm ⁻¹' (chartAt H x₀).target` and needs only `I.IsInteriorPoint x₀`.

**Main module `NativeTransverseField`.**
- **Checkpoint 1.**
  - The tube is open.
  - The tube is interior: Codex's `NormalChartInterior.morseNormalChart_ball_interior` on `F.π c₂ x`, transported
    by `F.flow_interior_iff`.
  - `w` and `ζ` are smooth.
  - `Ω` is open, and `G 0 = id`.
  - `G` is smooth on `Ω` (`F.smooth`, `χ`, the smooth lift).
  - `g` is preserved locally, and `ζ` contracts.
- **Checkpoint 2.**
  - The section `Z` is smooth (the native velocity lemma at interior points).
  - `dfV g Z = 0`, `dζ(Z) = −ζ`, `dζ(V) = 0`, and `Z = 0 ↔ ζ = 0`.
  - `ζ` is invariant under the actual flow, via `F.π_flow`. Its small-ball/level premise is DERIVED from the
    honest regular-domain input: every band point avoids every closed small ball (time 0).
- **Checkpoint 3.** `nativeTransverseFieldTarget_holds`, with the exact unchanged target, and ONE all-owned
  std3/safety/exact-type gate.

## Boundaries

- I do not redo DS184's buffers, avoidance or margins; the regular-domain input is used raw.
- Not done here: the cone/radius control and the full cancellation field.
- Every unsuccessful receipt is kept, and a SHA handoff follows.
- No push, and no account, model or permission change.
