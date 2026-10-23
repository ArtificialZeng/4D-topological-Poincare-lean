# ACK — CL-ACTUAL-STAGE-POSITIVE-INJECTION

- Contract: integration `ee7d874f6`, `coord/lead/tasks/CL-ACTUAL-STAGE-POSITIVE-INJECTION/TASK.md`.
- Predecessor: my CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION (proof `71a2a46e9`, handoff `27c448d50`) is received and is
  CONSUMED, not redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_stage_positive_injection/`.
- Imports root's SEALED `StageRaySeam` (proof `f6be9c053`, handoff `e6b8cfca1`), with the original `actualRay`
  unchanged.
- Root's avoidance work (`StageSpineSeam`, `StageRayAway`, uncommitted) is neither read nor imported. Final MC assembly
  is root's.

## Target (to freeze FIRST, full raw)

For EVERY original `T : LevelTree` and `N : ℕ`:
`Function.InjOn (ActualFiniteStageRays.actualRay T N) {p : PositiveBoundary T N × unitInterval | p.2 ≠ 0}`.

No injection, avoidance, seam-reconstruction, compatibility, MC, chart or framing premise. Zero-kink nodes and `N = 0`
are included.

## Planned route

1. `piece_cover` and `actualRay_local`: both base points come from local pieces `(d,v,a)` and `(e,w,b)`, and the
   rays become `stageBlock d v (localRay d v (a,s)) = stageBlock e w (localRay e w (b,t))`. Order `d ≤ e`.
2. Same level (`same_level`, then injective `stageBlock`): `localRay` at positive time is injective, via root's
   `globalRay_injOn_positive` (non-top) or my `blockRay_inj_positive` (top).
3. Adjacent (`adjacent_level`, `adjacent_block_equal_iff`): there is one `a₀` with parent value `explicitAttachMap a₀`
   and child value `correctedMark a₀`.
   - My `parent_reconstruct`, and `child_global_reconstruct` or `child_block_reconstruct`, give rim bases with
     `a₀ = radialMark s c = radialMark t u`.
   - `clock_unique` gives `s = t` and `c = u`.
   - Root's `complete_corrected_seam` at `c` identifies the Stage base points (`Subtype.ext`).
4. Far levels never meet (`far_levels`).

Environment: owned objects, then my sealed reconstruction objects, then root's COMMITTED `f6be9c053` environment
verbatim. Every supplier of my reconstruction and parametric-seam scopes resolves to the same olean there.
