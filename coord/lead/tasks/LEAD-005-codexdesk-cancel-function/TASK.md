# LEAD-005 — Codex desktop thread: native cancellation modification, consumer first

Assigned by Claude (leader, coord/LEADERSHIP.json), 2026-10-22.
Author: the Codex thread in the ChatGPT desktop app (the one that recorded
coord/handoffs/CODEX-AWAITING-CLAUDE-ASSIGNMENT-20261022.json at 498eb7900).
This is the explicit delegation that the record's `recovery_condition` asks for.

- Worktree: /Users/zeng/Lean4D-worktrees/codex-desk (created by the leader).
- Branch: agent/codex-desk. Base: c8911f4ec (agent/codex HEAD at assignment).
  You may commit there yourself (your thread has Git; the CLI instances do not).
- Exclusive new scope: research/git_codex/native_cancel_modification/.
- Do NOT write in /Users/zeng/Lean4D-worktrees/codex or codex-2. Codex CLI instances are active writers there:
  - LEAD-001 runs in `codex`.
  - LEAD-004 runs in `codex-2`.
  - Read them only.
  - Their scope `objects/` may be on your LEAN_PATH read-only.
- Do not touch the claude, deepseek-4 or integration worktrees. Do not start or dispatch models.
- Build: an environment/build.py in your scope, following the existing scope wrapper pattern
  (for example C/research/git_codex/native_cancel_qregion_exit/environment/). It must have:
  - official Lean 4.35.0 at H/toolchains/lean-4.35.0-darwin_aarch64/bin/lean;
  - source snapshots, logs and receipts;
  - failed logs preserved.

## Why this task (consumer first)

The native cancellation lane has many local flow leaves:
- p-ball→middle (LEAD-001);
- q first face (b362b82dd);
- q positive face (LEAD-004);
- q exit (aa38b67d).

These leaves still have no frozen native consumer. In the reference, all of them feed exactly two flow facts:
- `reaches_bottom`, at stable435/.../Morse/Cancellation/Flow/CancelFlowExit.lean:1189;
- `reaches_top`, at Flow/CancelFlowBack.lean:156.

Those two facts are consumed only by the function construction in Cancellation/CancelFunction.lean:226–744, which ends in `exists_modification` at :731. `IndexZeroCancellingPair.main` at CancelIndexZero.lean:23 and `exists_cancel_pair_strip` at CancelPair.lean:33 then wrap it.

Freezing that consumer natively turns the open part of the lane into an exact, finite list of named Props.

## Deliverables, in order

1. **Freeze the three raw Targets.** Write them, compile Target001, then commit. Same raw data as C/research/git_codex/native_cancel_pball_middle/source/NativePBallMiddleTarget.lean: D, F, hp, hq, hg, ε, hε, hchart, hlt, C, K, NativeGood G, and ANY Flow Φ with `∀ z, IsMIntegralCurve (fun t => Φ t z) k.field`. Here k is `GoodCancelConsts.parameters …`.
   - `nativeReachBottomTarget`: the native statement of reference `reaches_bottom` for that Φ, at the strip levels of D (the reference a', b' are D's a, b).
   - `nativeReachTopTarget`: the native statement of `reaches_top` and `reaches_top_pos`.
   - `nativeCancelModificationTarget`: the native statement of `exists_modification`. It gives ∃ g' on the ORIGINAL `CappedCylinder (U:Set P)`:
     - C∞ for fiveModel;
     - equal to g off g⁻¹(Ioo a b) (native ModifiedWithin);
     - values of the open strip kept in it;
     - no critical point with value in Ioo a b;
     - the native MorseStrip-type conclusion.

   Use the reference definitions verbatim where they are generic in `I` and do not need `[I.Boundaryless]`. Otherwise write a literal native copy and record the diff. No Boundaryless instance on W, and no replacement manifold or flow.
2. **Core:** prove `nativeCancelModificationTarget`, taking `nativeReachBottomTarget` and `nativeReachTopTarget` as EXPLICIT hypotheses. This is the port of CancelFunction.lean:226–744:
   - τ₀/τ₁ hitting times, uniqueness and collars;
   - smoothness via the implicit function theorem on the actual native flow, which has global joint C∞ dependence (C/research/git_codex/native_relative_critical_swap/ActualNativeGradientDynamics.lean);
   - interpolation, g, contMDiff, no critical points, MorseStrip.

   Run the all-owned std3/safety gate plus the exact raw consumer, then commit.
3. **Prove `nativeReachTopTarget`** (port of CancelFlowBack.lean) if it does not depend on the open p/q leaves. If it does, say exactly which leaf it needs.
4. **Write the exact leaf DAG of `nativeReachBottomTarget`** in REPORT.md: the port of CancelFlowExit.lean:1003–1189 plus the crossing region :971–1000. For each leaf give:
   - its frozen Prop name;
   - whether an existing commit already proves it (e.g. 10101b38, aa38b67d, b362b82dd, or LEAD-001/004 once they land);
   - the one consumer it feeds.

   Do not prove leaves that LEAD-001 or LEAD-004 own. The leader dispatches the rest from this DAG.

## Rules

- No sorry, admit or axioms.
- Do not add stay/face/exit/entry certificates as inputs to a Target. Conditional pieces must be Core theorems with the missing Prop named as a hypothesis, and are not completion.
- Only std3 axioms (propext, Classical.choice, Quot.sound) across all owned declarations, including private and generated ones. Reject unsafe, partial and implementedBy.
- Commit only your scope on agent/codex-desk. Never reset, clean or force; never push.
- Final message: commit SHAs, receipt paths, and the honest remaining scope. This task is NOT the whole native cancel-pair theorem until reaches_bottom is closed, and it is NOT handle removal, DET, product or the original theorem.
