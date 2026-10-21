# RECEIPT — CL-NATIVE-CANCELLATION-TRANSIT (root dispatch `03dd31f8e8c7cce035280cfb140c659b3bf1217d`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_cancellation_transit/`; ACK `ac889a496`.

## Read-only sources

- **Reference.** `stable435/.../Morse/Cancellation/Setup/CancelSetup.lean:157–397` (`f_z₀`/`f_z₁`, `f_flow_z₀`,
  `flow_transitTime_mem_modelBall`, `y₀`, `morseNorm_y₀_sq`, `y₀_ne_zero`, `z₁_mem_bottom`, `flow_z₀_ne_z₁_orbit`,
  `exists_other_arm_exit`, `flow_z₀_ray_general`) and `Isolate.lean:975` (`exists_first_time`). These are ported,
  NOT imported. The reference `IndexZeroCancellingPair` is not used.
- **Codex's entry theorem**, called and not reproved: `RelativeGradientFlow.mem_modelBall_of_mem_indexZeroBasin`,
  module `NativeIndexZeroBasinLevelEntry`, committed in Codex `2b30ef5f8`.
  - source sha256 `e243438e5dabc9543a31aa62a56b8661936c21afee67132adeee67b00833d345`;
  - olean sha256 `7d0f9c199c731e6d01160209aff2e99eb9157f19086f9837afa5df52940d273f`.
- **My flow ray**, called: `IndexZeroFlowRay.native_flow_ray_of_index_zero` (`c7fb177b8`).
- **Other native APIs**, consumed and not edited:
  - `F.nativeGoodPairAt` (`NativeCommonEpsilonBridge`);
  - `NativeBridgeArmGeometry`: `armPt`, `armPt_mem_leftModelSphere`;
  - generic `MorseNormalChart.f_chart_of_mem_leftModelSphere`;
  - `F.f_flow_eq_sub_of_levels` (`NativeGradientRegularTransport:142`);
  - `F.flow_mem_indexZeroBasin_iff`;
  - `NativeBridgeClassBase`: `F.leftSphere_terminal`, `F.nativeCaptured_index_zero_eq_basin`;
  - `F.bottom` (`NativeBottomBasinSeparation`);
  - `F.continuous_flow_curve`, `F.add`, `F.flow_zero`.
- **Exact target.** `source/NativeCancellationTransitTarget.lean`, sha256
  `6230fee5980fc06585728853c25c906cc611be0c3bbec2418dda6d21cdefd949`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt` at integration `03dd31f8e`. Root's own builds: `-001` exit 1 (an earlier root source with a
  syntax error, sha `8e873de9…`) and `-002` exit 0 (the current source).

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `59a3d73d8fff7539de7ff52c20d3e91e8836c7b1c4d751ac994140a45a7abd6f`), with 627
  `LEAN_PATH` entries.
- Self-watchdog: build 8 s, gate 10 s, peak RSS < 4.2 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeCancellationTransit.lean` | `50a6c3fda44a5d75e0e0fe926527ddd5bacbfb148f324009ff8f1e66fd5d1eac` | `build/NativeCancellationTransit-001`: exit 0, no messages (first build) |
| `source/GateNCT.lean` | `8c64f6be78e2036b4a0f4f3e0ae289b2687dd00ebdeb64fd6591d3356a6d9080` | `build/GateNCT-001`: exit 0 (first run) |

The olean, not committed, is `NativeCancellationTransit.olean`, sha256
`5c7d5ac2aebfaf1c16373e8e4d15f93d6313b01827a4ac2d7b62f8b84400f5a1`.

## Attempt history

There are no failed attempts by Claude: the source compiled clean on its first build, and the gate passed on its
first run.

## Gate (`build/GateNCT-001.log`)

- The gate is strict. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- It covers `NativeCancellationTransit` (own) and `NativeCancellationTransitTarget` (root's spec, audited for safety).
- Result: `MODULE NativeCancellationTransit 6`, `MODULE NativeCancellationTransitTarget 6`, `COUNT 12`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `native_cancellation_transit`,
  `nativeCancellationTransitTarget_holds` and `exists_first_time'`.
- `nativeCancellationTransitTarget_holds` has LITERALLY the type
  `NativeCancellationTransitTargets.nativeCancellationTransitTarget`.
- An independent `example` re-proves the target for arbitrary `P`/`U`/`g`/`a`/`b`.
- The output is concise, with no pp.explicit dump.
- The source contains no `sorry`, `admit` or `axiom`.
