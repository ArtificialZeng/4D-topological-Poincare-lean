# RECEIPT — CL-NATIVE-INDEXZERO-BASIN-CUTOFF (root dispatch `fa71df4e98e5d3ff0d79d68077b0c4ce4fd501b9`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_indexzero_basin_cutoff/`; ACK `c1e901809`.

## Read-only sources

- **Reference.** `stable435/.../Morse/Cancellation/Setup/Isolate.lean:850–977` (`f_p_le_of_mem_modelBall_index_zero`,
  `bottomAt`, `isOpen_bottomAt`, `disjoint_bottomAt_basin`, `mem_bottomAt_or_exists_basin`, `exists_basinCutoff`) and
  `Strip/Terminal.lean:225–252` (`disjoint_basin_basin`, `eventually_f_flow_lt`). These are ported, NOT imported.
- **Native APIs**, consumed and not edited:
  - Codex `actual_relative_low_handle_elimination/NativeIndexZeroBasinTube`: `indexZeroBasin`,
    `isOpen_indexZeroBasin`, `flow_mem_indexZeroBasin_iff`;
  - Codex `native_relative_critical_swap`:
    - `NativeModelFlowConfinement.flow_mem_of_negPart_eq_zero`;
    - `NativeThickFlowRegions`: `mem_regularFlowDomain_or_exists_throughBall`, `throughBall`;
    - `NativeRegularFlowDomain`: `f_flow_eq_sub_of_mem_regularFlowDomain`, `π_notMem_closedSmallBall`;
    - `NativeGradientRegularTransport`: `f_flow_le`, `sub_le_f_flow`;
    - `NativeGradientFlowLaws`: `hasDerivAt_f_flow`, `flow_zero`, `continuous_flow`, and the field `add`;
    - `NativeBoundaryFlowAvoidance.flow_not_mem_chart_of_boundary`.
- **Exact target.** Codex `native_single_target_lowering/source/ClaudeBasinCutoffTarget.lean`, sha256
  `a2e643dab8a330fdee80e6728fb453c7c17c3e6969d02b6d726eedaaf95f9591`; its olean has sha256
  `c379e8d0d380b6c443fba2a7fbe5583fd837486b9ab90dd78a28ad0965ad1ab1`. The file was UNTRACKED in the Codex worktree
  when checked. A byte-identical snapshot is in `build/ClaudeBasinCutoffTarget.snapshot.lean.txt`.

## Runtime

- Official Lean 4.35.0 (`lean-4.35.0-darwin_aarch64`).
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `220eef840f08693d9e2c550e32a1b130bb69d76ac3d33561e0a48273b859fb0c`), with 619
  `LEAN_PATH` entries.
- Self-watchdog on every run: 9–25 s each, peak RSS < 4.3 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeIndexZeroBasinCutoff.lean` | `498ccc0f34f3c7236e72a7ea69a08815c79554183022e03223c73401d401e629` | `build/NativeIndexZeroBasinCutoff-003`: exit 0, no messages |
| `source/GateNZB.lean` | `fc027aaf84170e5a9eb1e8873a1f7aeaa85f7def49d8dad0148f900b981ffa69` | `build/GateNZB-002`: exit 0 |

The olean, not committed, is `NativeIndexZeroBasinCutoff.olean`, sha256
`d27ac013064dbd7b0ca4ff93d201586c8e8946a3326fdc6dbf1e5acbb9d8e56d`.

## Honest attempt history

- `NativeIndexZeroBasinCutoff-001`: exit 0, with lint and deprecation warnings only: unused `T2Space`,
  `Set.mem_setOf_eq`, `if_pos`/`if_neg`. The whole proof compiled on this first build.
- `NativeIndexZeroBasinCutoff-002`: exit 0. Two `T2Space` lints remained; the 001 output had been truncated by my
  `head`.
- `NativeIndexZeroBasinCutoff-003`: exit 0, clean. This is the final source.
- `GateNZB-001`: exit 1. The audit passed (MODULE 19, COUNT 19, STD3), but the exact-type `example` failed with
  `Unknown identifier Euclidean4` because it was outside the project namespace.
- `GateNZB-002`: exit 0. The `example` was moved into `namespace Poincare4D.NativeRelativeCriticalSwap` with the
  source's opens.

## Gate (`build/GateNZB-002.log`)

- The gate is strict and ALL-owned over `NativeIndexZeroBasinCutoff`.
- It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeIndexZeroBasinCutoff 19`, `COUNT 19`, `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms exists_native_basinCutoff` gives `[propext, Classical.choice, Quot.sound]`.
- `#check @` prints the exact types of the terminal theorem and of the CP0 pieces.
- **Exact-type check.** An `example` proves `ClaudeBasinCutoffTarget.nativeBasinCutoffTarget` for arbitrary `P`,
  `U`, `g`, `a`, `b` and `crit`, by `unfold`, `intro`, and `exact exists_native_basinCutoff …`.
- The source contains no `sorry`, `admit` or `axiom`.
