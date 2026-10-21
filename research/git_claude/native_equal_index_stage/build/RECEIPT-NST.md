# RECEIPT — CL-NATIVE-EQUAL-INDEX-STAGE CP0–CP3 (root dispatch `d726c2c123cd0adb6d6dc5f6b0e9de1644ff3fb8`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`, exclusive scope
`research/git_claude/native_equal_index_stage/`. ACK: `c4cb3208f`.

## Runtime (official)

- Lean 4.35.0 (`eb6cafb7290e`, the binary of the frozen native `environment.json`).
- `compile-nst.sh` builds `LEAN_PATH` in this order:
  1. this scope's `objects`;
  2. my `native_finite_twist/objects` (`1b455aa16`);
  3. my `native_equal_index/objects` (`b37b1d9cb`);
  4. DeepSeek DS173 objects (`5f40832d3`);
  5. the EXACT `LEAN_PATH` of DeepSeek DS174's environment (`f53094fe6`): DS174/DS172/DS171/DS170 and Codex
     low-handle object prefixes, followed by the frozen native 375-entry `LEAN_PATH` (`ff37ddebe`).
- Only supplier object prefixes are added. No supplier source is edited and nothing is rebuilt.
- Every build ran under a self-watchdog: kill above 50 GB RSS or 150 s. Peak RSS was 3.3–4.0 GB and each build
  took 4–8 s.

## Frozen suppliers (working-tree blob = blob at the fixed commit, all MATCH)

| file | commit | blob |
|---|---|---|
| `NativeFiniteTwist.lean` | `1b455aa16` | `af0204eecdfe0f7e2168741f322c0442b5bca318` |
| `NativeEqualIndexEnds.lean` | `b37b1d9cb` | `74fb1f7c346ff91a8404dae655d322fde68d2e68` |
| DS173 `NativeArmFlowComparison.lean` | `5f40832d3` | `7a306d4c8bcdd153d848ac9d9c05253b9c69531c` |
| DS173 `NativeArmAvoidsOfTube.lean` | `5f40832d3` | `3509e2918eac121b4aa900da4f2467445fdbc432` |
| DS174 `NativeCommonEpsilonSetup.lean` | `f53094fe6` | `bb4d78ad4cd9dc3e0d0e426ac447a7fc5a0d1d01` |
| DS172 `NativeFiniteShrinkAll.lean` (via DS174) | `c3503c6e4` | `f9576e69bff3257fbf622a895145fd2a6317f1ff` |

The reference `EqualIndexPosition.lean` is ported, not imported, with provenance in the source:
- lines 363–396, 553–611: generic helpers;
- lines 610–671: setup and invariant;
- lines 814–998: the step;
- lines 1031–1075: the induction.

## Sources

| file | sha256 | compile |
|---|---|---|
| `NativeEqualIndexStage.lean` (CP0–CP2) | `c84b79230eb457b3314e327d94f6b67f4ee657b07f7f136db8431148b7728642` | exit 0, no messages, 7 s (`build/compile-NativeEqualIndexStage.txt`) |
| `NativeEqualIndexStageOriginal.lean` (CP3, consumes DS174) | `9d9085a9691d872e839f88e2a05b650aabc7aa753eb5aacb8ada6e886a2f237d` | exit 0, no messages, 4 s |
| `compile-nst.sh` | `e44fad55223feba760b97243c74261ce14aa0f362d3da506f8d916356f113884` | |

Earlier passing builds are preserved in `build/*-attempt*-PASS-*.txt`:
- attempt 1 had 3 unused-`T2Space` lint warnings;
- attempt 2 was before `F₀` was made explicit.

## Strict ALL-owned gate (`build/GateNST.lean.txt` → `build/gate-NST.txt`, exit 0, no `pp.deepTerms`)

```
MODULE	NativeEqualIndexStage	44
MODULE	NativeEqualIndexStageOriginal	2
COUNT	46
STD3	#[propext, Classical.choice, Quot.sound]
```

The gate prints the full `NativeStageSetup` structure and the full `NativeStageInv` definition. Every terminal
theorem (`base`, `step`, `exists_nativeStageInv_all`, `exists_nativeEqualIndexStage_of_original`,
`exists_uniform_tube_disjoint`) depends on `[propext, Classical.choice, Quot.sound]` only.

## Control (expected failure)

`ControlBaseNonempty`: the base invariant does not make any point processed for free. It fails with "Type
mismatch … `NativeStageInv D₀ ?m D₀ ?m crit₁ ∅ ε` … expected … `{q}`".

## Not claimed

The global pair-tube / open-thickening / `no_ball_of_tube_point` / all-pairs stages, the bridge, cancellation, a
proper product, Poincaré. `hinj` and `hidx` (CP3) remain DS174's honest outstanding original-Morse inputs.
