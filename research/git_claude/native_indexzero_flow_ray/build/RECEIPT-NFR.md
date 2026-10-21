# RECEIPT — CL-NATIVE-INDEXZERO-FLOW-RAY (root dispatch `9dc84d2b48d71104ee31bafad4ab4aa2c55175be`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_indexzero_flow_ray/`; ACK `40f055a4e`.

## Read-only sources

- **Reference.** `stable435/.../Morse/Cancellation/Setup/CancelSetup.lean:22–31` (`modelField_index_zero_apply`,
  `morseNorm_smul`) and `CancelSetup.lean:63–156` (`flow_ray_of_index_zero`). These are ported, NOT imported.
- **Native APIs**, consumed and not edited. From Codex `native_relative_critical_swap`, via the root target's import
  `NativeIndexZeroBasinTube`:
  - `NativeModelFlowConfinement`: `flow_mem_of_negPart_eq_zero`, `hasDerivAt_symm_flow_Icc`;
  - `NativeGradientFlowLaws`: `flow_crit`, `flow_neg_flow`, `flow_zero`.
- **Generic Boundaryless-free DG lemmas:**
  - `MorseNormalChart`: `symm_image_eq`, `R_pos`, `hχ0`, `hsrc`;
  - `GradientLikeStrip.modelBall_subset_image_ball`, `morseNorm_zero`;
  - `ModelField`: `modelField`, `modelDesc`, `theta_pos`, `exists_theta_bound`, `morseNorm_nonneg`,
    `morseNorm_eq_zero_iff`.
- **Mathlib:** Grönwall (`norm_le_gronwallBound_of_norm_deriv_right_le`, `gronwallBound_ε0_δ0`) and
  `intermediate_value_Icc'`.
- **Exact target.** `source/NativeIndexZeroFlowRayTarget.lean`, sha256
  `6c02d707ad7ad11dbb522d923edbc517444a9426651f5226a59f6c3c43f80674`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt` at integration `9dc84d2b4`. The root-prepared build `build/NativeIndexZeroFlowRayTarget-001`
  (exit 0) is used unchanged.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `e66571e39a01f25bb5d55141629d3b3478c911f86357fd38415901b72b41f181`), with 623
  `LEAN_PATH` entries.
- Self-watchdog: build 6 s, gate 7 s, peak RSS < 3.9 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeIndexZeroFlowRay.lean` | `af1bc71fd197a87a3aa4de197fa8ad9c1609cb262bb7a25098037e80023b514a` | `build/NativeIndexZeroFlowRay-001`: exit 0, no messages (first build) |
| `source/GateNFR.lean` | `33e5fcf03ed5612b15a2a224c67ea8bcd81d086b3a6ad55d89df7c32c449d8eb` | `build/GateNFR-001`: exit 0 (first run) |

The olean, not committed, is `NativeIndexZeroFlowRay.olean`, sha256
`1c75ce0ebf5dd75e010af73f56e79782e933318ff37bb533bb06b760922e7a1c`.

## Attempt history

There are no failed attempts: the source compiled clean on its first build, and the gate passed on its first run.

## Gate (`build/GateNFR-001.log`)

- The gate is strict. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- It covers `NativeIndexZeroFlowRay` (own) and `NativeIndexZeroFlowRayTarget` (root's spec, audited for safety).
- Result: `MODULE NativeIndexZeroFlowRay 13`, `MODULE NativeIndexZeroFlowRayTarget 3`, `COUNT 16`, `STD3
  #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both `native_flow_ray_of_index_zero` and
  `nativeIndexZeroFlowRayTarget_holds`.
- `nativeIndexZeroFlowRayTarget_holds` has LITERALLY the type
  `NativeRadialFlowTargets.nativeIndexZeroFlowRayTarget`.
- An independent `example` re-proves the target for arbitrary `P`/`U`/`g`/`a`/`b`/`crit`.
- The source contains no `sorry`, `admit` or `axiom`.
