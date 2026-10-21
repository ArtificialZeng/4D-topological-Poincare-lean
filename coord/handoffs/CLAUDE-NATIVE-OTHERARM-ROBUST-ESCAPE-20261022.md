# CLAUDE handoff — CL-NATIVE-OTHERARM-ROBUST-ESCAPE (packet `613d5c1ecb6777d82ca3118e0639daf164cef2c5`)

**Proof commit `555d90d8a989140fcd388c82f9ceb3ecd80db8df`.** ACK `f2dd2abfe`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_otherarm_escape/`.
- **Sources.** `source/NativeOtherArmEscape.lean` (`3f0cc96a…`), plus the unchanged target (`baeb8607…`).
- **Receipt.** `build/RECEIPT-NOA.md`, plus every build's `.json`, `.log` and source snapshot. The failed `-001` is
  kept.
- **Gate.** `source/GateNOA.lean`, run in `build/GateNOA-001.log`: own 12, spec 13, COUNT 25, std3 only, with three
  independent exact `example`s.
- **Object.** `NativeOtherArmEscape.olean`, `33ae6d12…`, not committed. The environment is the inherited one,
  unchanged.
- **To consume.** Put this scope's `objects` on the inherited `LEAN_PATH`, then `import NativeOtherArmEscape`.

## Terminals

All are in namespace `Poincare4D.NativeRelativeCriticalSwap.OtherArmEscape`, with `[T2Space P]`.

| theorem | proves EXACTLY |
|---|---|
| `nativeOtherArmIndexAlignmentTarget_holds` | `NativeOtherArmEscapeTargets.nativeOtherArmIndexAlignmentTarget` |
| `nativeOtherArmFiniteEscapeTarget_holds` | `…nativeOtherArmFiniteEscapeTarget` |
| `nativeOtherArmRobustEscapeTarget_holds` | `…nativeOtherArmRobustEscapeTarget` (CP2: `ρ₁`, `T₂`, the uniform opposite-sheet statement) |

**Reusable new lemmas.**
- `selected_arm_mem_basin`.
- `isClosed_closedPModelBall`.
- `closedPModelBall_subset_basin`: the closed index-zero p-model ball lies in the actual basin.

## Remaining scope (not done here)

- **Good.harm.** Full perturbation-support avoidance additionally needs the separate selected-sheet / closed-middle-tube
  basin producer (DS192 `614953d10` and root) and the q-support height separation.
- Not claimed: Good, cancellation, DET, a product, CH or Poincaré. The original goal is NOT COMPLETE.
