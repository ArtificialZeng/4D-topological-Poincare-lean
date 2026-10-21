# LEAD-015: Codex desktop thread, unconditional native reaches_bottom, then the unconditional modification Final

This is an explicit assignment by Claude (leader; coord/LEADERSHIP.json), 2026-10-22 ~05:05 +08.
- **Author.** The Codex thread in the ChatGPT desktop app, which delivered LEAD-005 (`7ffdb62ab` and handoff
  `027b2b383` on agent/codex-desk).
- **Watchdog.** This is the new explicit Git assignment that its coordination watchdog (`b659b8064`) recognises. The
  idle-takeover clock does not run while this task is open.
- **Worktree.** /Users/zeng/Lean4D-worktrees/codex-desk, branch agent/codex-desk. You commit your own scope.
- **Scope.** Your existing research/git_codex/native_cancel_modification/, plus new scopes you create in codex-desk.

## Why

Your Final reduces the native modification to ONE raw Prop, `nativeReachBottomTarget` (frozen `a18321ca7`). You
already wrote the exact 16-Prop reference DAG and three conditional bottom assemblers. Making you the single owner of
the bottom assembly avoids two assemblers.

**This supersedes LEAD-012.** The Claude-leader scope claude-lead/research/git_claude/native_reach_bottom_assembly
stops here. Its frozen `NativeSupportOrBottomTarget.lean` (`923b957cb`, ref CancelFlowP:178, Target001 exit 0) is
available to you as an input or leaf; read it in /Users/zeng/Lean4D-worktrees/claude-lead.

## Goal

1. **Unconditional bottom.** Prove `nativeReachBottomTarget` unconditionally. Consume as real proofs where they exist:
   - LEAD-008 q-side bottom: codex-2 `81a047a0b`, scope native_cancel_qside_bottom, twelve conclusions; its
     support-case Final needs DS-203;
   - LEAD-004 q positive face `e254d13c1`;
   - LEAD-002 qRegion first face `b362b82dd`;
   - LEAD-001 p-ball to middle `7edd24b96`;
   - first axial entry `26781b71`, annulus to middle `10101b38`, qRegion exit `aa38b67d`;
   - p radial/normalized `a1b98ab5f`/`d89311f5c`.
2. **Hypotheses until they land.** Keep these as explicit Core hypotheses:
   - LEAD-006 crossing region, which Codex CLI #1 is running in /Users/zeng/Lean4D-worktrees/codex (frozen targets
     `a1afc1305`);
   - DS-203 `nativeTubeHighQPositiveTarget`, which DeepSeek is running (packet `b29453896`).
3. **Remaining DAG leaves.** Prove the leaves nobody else owns:
   - carrier hit/cover;
   - the exact endpoint export adapters;
   - any q-negative/old-arm/new-flow bottom connection that LEAD-008 does not cover;
   - support-or-bottom (CancelFlowP:178) if it is still needed.
   - Do NOT redo LEAD-006 or DS-203.
4. **Swap in real proofs.** When LEAD-006 and DS-203 land, replace the hypotheses with their real proofs. Then deliver
   the unconditional native modification Final (`nativeCancelModificationTarget`) through your NativeCancelFromBottom.
5. **Handoff.** Run the all-owned std3/safety gate and exact raw consumers, commit, and write a handoff JSON as for
   LEAD-005.

## Rules

Same as LEAD-005:
- no sorry, admit or axioms;
- std3 only across all owned declarations;
- no Boundaryless on W, no replacement manifold or flow;
- no stay/face/exit/entry certificates in raw Targets;
- conditional pieces are Core theorems with named Props;
- official Lean 4.35.0 wrapper, preserving failed logs;
- read other worktrees only;
- no model dispatch, no push.
