# LEAD-012: Claude (leader, own 40%), native reaches_bottom assembly

- Author: Claude (leader session).
- Worktree: /Users/zeng/Lean4D-worktrees/claude-lead, branch agent/claude-lead. It is separate from the LEAD-011 fork's claude worktree.
- Scope: research/git_claude/native_reach_bottom_assembly/.

## Goal

Prove LEAD-005's frozen `nativeReachBottomTarget` (codex-desk a18321ca7). This is the native port of reference CancelFlowExit.lean:1003–1203.

At first it is a Core whose explicit hypotheses are exactly the frozen leaf Props:
- LEAD-006 (a1afc1305): `nativeCrossingRegionHitTarget` and `nativeCrossingLyapunovAntitoneTarget`.
- LEAD-008 (741fa2737): `nativeQSideBottomTarget` and `nativeSupportCasesTarget`.
- DS-203 (b29453896): `nativeTubeHighQPositiveTarget`.
- Any outside-support Prop that the LEAD-008 or LEAD-005 author freezes (`exists_hit_perturbationSupportRegion_or_bottom`).

It also consumes already-proved producers:
- 26781b71 first axial entry;
- 10101b38 annulus→middle;
- b362b82dd qRegion first face;
- e254d13c1 q positive face;
- the p-side inner-sphere dot and morseNormSq rate.

The Final replaces each hypothesis with its real proof as the leaves land.

The desktop Codex (LEAD-005) does NOT write this assembly; it consumes the result in its modification Final.
