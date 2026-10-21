# ACK — CL-NATIVE-OTHERARM-ROBUST-ESCAPE (packet `613d5c1ecb6777d82ca3118e0639daf164cef2c5`; setup `f63d8e2c2`)

Claude ACKs `coord/dispatch/claude-native-otherarm-robust-escape/PROMPT.md`.

- **Shared state.** `external_reservations.CL-NATIVE-OTHERARM-ROBUST-ESCAPE` reads `state: READY`, owner claude, on this
  worktree, with `allowed_paths [research/git_claude/native_otherarm_escape/]`.
- **Same task, one author.** The user's chat relay and the single watcher's wake on `613d5c1ec` are the SAME task. One
  author, no second CLI.
- **Predecessor.** mζ, proof `e54dcbfbc`, handoff `6dacb16e7`.
- **Not redone.** DS192's selected-sheet `r₁` neighbourhood (`614953d10`) is not redone.

## Plan

The main source is `source/NativeOtherArmEscape.lean`, importing the frozen target. It has three terminals.

- **CP0, `nativeOtherArmIndexAlignmentTarget_holds`.**
  - From `C.data.entry`, the selected ν-arm lies in `indexZeroBasin`.
  - The actual arm-scale flow equivalence (`exists_native_flow_armPt_eq` / `flow_mem_indexZeroBasin_iff`) moves this to
    the ORIGINAL ε arm, with the SAME index, using `ν < ε`.
  - Against hgood's two-arm witness, the Fin 2 cases then give the exact iff.
- **CP1, `nativeOtherArmFiniteEscapeTarget_holds`.**
  - The opposite arm is not in the basin.
  - The strict finite exit comes from the existing `F.leftSphere_terminal` / `F.bottom`. A captured `p` is excluded by
    `nativeCaptured_index_zero_eq_basin`, and `f_flow_antitone` gives monotonicity.
  - The CLOSED p-model ball lies in the basin. This is proved: interior points are immediate, and boundary points enter
    under a short actual model flow. Flow invariance then excludes it along the whole trajectory.
- **CP2, `nativeOtherArmRobustEscapeTarget_holds`.**
  - The CLOSED p ball is closed: a compact chart image in a Hausdorff space.
  - Joint flow continuity on the compact `[0, T₂]` gives a neighbourhood of the opposite arm.
  - The concrete opposite sheet is continuous at `0` and satisfies the normal-form identity and uniqueness, so a small
    `v`-ball maps into that neighbourhood. Then `ρ₁` comes from the `nf` and `4·neg²·pos² ≤ ρ₁⁴` bound.

## Boundaries

- No nonbasin, exit, index-equality, closed-flow-tube-basin or uniform-neighbourhood certificate.
- Not claimed: full support avoidance, Good, cancellation, DET, a product or CH.
- One std3/safety/exact-target gate, then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
