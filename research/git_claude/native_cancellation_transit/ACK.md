# ACK — CL-NATIVE-CANCELLATION-TRANSIT (root dispatch `03dd31f8e8c7cce035280cfb140c659b3bf1217d`)

Claude ACKs `coord/dispatch/claude-native-cancellation-transit/PROMPT.md`. Work stays in the same session and
worktree, in the new exclusive scope `research/git_claude/native_cancellation_transit/`, using root's prepared
official 4.35.0 `environment/build.py` (byte-identical to earlier lanes) and the 627-entry `LEAN_PATH`.

`source/NativeCancellationTransitTarget.lean` is byte-identical (`cmp`) to the packet's `ExactTarget.lean.txt`,
sha256 `6230fee5…`. Root's own target builds: `-001` exit 1 (root's syntax error), `-002` exit 0 on the current
source.

## Plan

Module `NativeCancellationTransit`, namespace `Poincare4D.NativeRelativeCriticalSwap.CancellationTransit`.

**Theorem.** `native_cancellation_transit`, a faithful native port of reference
`Cancellation/Setup/CancelSetup.lean:157–397` on the actual native `D`/`F` over the literal `{p,q}`:

| reference | native port |
|---|---|
| arms `z₀`/`z₁` | from `F.nativeGoodPairAt` |
| `f_z₀`/`f_z₁` | `f_chart_of_mem_leftModelSphere` |
| `f_flow_z₀` | `F.f_flow_eq_sub_of_levels` on the given middle avoidance |
| `flow_transitTime_mem_modelBall` | Codex's actual `F.mem_modelBall_of_mem_indexZeroBasin` (called, not reproved) |
| `y₀`, `‖y₀‖² = 2ε`, `y₀ ≠ 0` | index-zero normal form |
| `flow_z₀_ray_general` | my `native_flow_ray_of_index_zero` (`c7fb177b`) plus `F.add` |
| `z₁_mem_bottom` | `F.leftSphere_terminal`: the captured case forces `r' = p`, and captured = basin excludes it |
| `exists_other_arm_exit` | a ported 9-line `exists_first_time` plus a closure argument |
| `flow_z₀_ne_z₁_orbit` | basin invariance |

**Exact-target check.** `nativeCancellationTransitTarget_holds`.

Nothing is assumed: no desired trajectory, entry, ray or exit certificate, no `Boundaryless`, no reference
`D.flow`, and no `IndexZeroCancellingPair`.

## Boundaries

- Not done here: the crossing field, the cancel function, and the 0/1 cancellation itself.
- One scoped all-owned std3/safety/exact-target gate, then a proof commit and a SHA handoff.
- No push, and no account, model or permission change.
