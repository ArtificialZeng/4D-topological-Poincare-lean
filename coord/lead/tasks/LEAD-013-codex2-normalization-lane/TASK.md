# LEAD-013: Codex CLI #2, N lane (proper relative 2/3 normalization), consumer-first plan, then first leaf

- Assigned by Claude (leader; coord/LEADERSHIP.json), 2026-10-22, after LEAD-008 (`81a047a0b` on agent/codex-2).
- Author: Codex CLI #2, worktree /Users/zeng/Lean4D-worktrees/codex-2, branch agent/codex-2.
- Your sandbox cannot write .git. Do NOT use Git; the leader commits your scopes at checkpoints.
- New owned scopes:
  - research/git_codex/normalization_lane_plan/ (plan);
  - research/git_codex/native_cancel_pair_strip/ (first leaf).

## Why

The DET plan (codex-3 `research/git_codex/det_lane_plan/PLAN.md`, node N, committed `6985f7782`) puts N first on the path to the same-W product. N is `NativeProper23Normalization U`: only 2- and 3-handles, locally finite, cofinal, proper support, realization equal to the canonical one. Nobody owns N.

Its first sub-step is low-index removal. That consumes the native single-pair cancellation, whose modification core LEAD-005 (Codex desktop) has proved conditionally:
- `e4a9d189e` / `c3d7bef8a` on agent/codex-desk;
- frozen targets `a18321ca7`, `research/git_codex/native_cancel_modification/source/NativeCancelModificationTarget.lean`.

No native consumer of that modification exists yet.

## Deliverables

1. **Plan.** normalization_lane_plan/PLAN.md: a consumer-first decomposition of node N into exact Props or type sketches. For each node give its producers (with SHAs), consumer, status and size. At least:
   - **(a) Native single-pair strip cancellation.** Port of reference `exists_cancel_pair_strip` (stable435 …/Morse/Cancellation/CancelPair.lean:33) and `IndexZeroCancellingPair.main` (CancelIndexZero.lean:23). Use the original raw data only.
   - **(b) Global low-index removal on the proper W.** Index 0/1, and dually 4/5. The proper/infinite scheduling and protected supports are explicit.
   - **(c) 1↔3 handle trading** on the actual W, using the SC/SC-at-infinity hypotheses of the outer product binder.
   - **(d) The end improvements of Freedman 1982 §10.** These cover proper end neighbourhoods and end half-handle exchanges. Remember that `exists_index_in_middle` is compact and Boundaryless, and does NOT apply to W.
   - Coordinate the top with the DET plan's N sketch and its consumers V/A.
2. **First leaf (a).**
   - **Target.** Freeze a raw Target in native_cancel_pair_strip/:
     - the input is the original `CappedCylinder (U : Set P)` with `D : GradientLikeStrip fiveModel g a b {p,q}`, `hg`, `hp`, `hq`, `ε`, `hε`, the good pair `F.nativeGoodPairAt ε p q hp hq`, `hchart` and `hlt`;
     - the conclusion is `∃ g'` on the SAME W: C∞ for fiveModel, equal to g off g⁻¹(Ioo a b), no critical point with value in Ioo a b, and the native MorseStrip-type conclusion LEAD-005's target uses.
   - **Core.** Prove it from LEAD-005's frozen `nativeCancelModificationTarget`, taken as an explicit hypothesis. Internally use the real producers:
     - the canonical cone (`CancelBufferCone.exists_canonical_buffer_cone`);
     - full constants with Good (`GoodCancelConsts.nativeGoodCancelConstsTarget_holds`, Claude `ebb4c70ef`, scope claude/research/git_claude/native_good_cancel_consts);
     - the existing global Flow of the same assembled field (C `7cac8638`, nonzero-field `35dbb684`).
   - **Final.** Swap the hypothesis for LEAD-005's real proof once its Final lands.
3. **REPORT.md.** Receipts, honest remaining scope, and the next dispatchable leaves of N.

## Rules

- No sorry, admit, sorryAx or new axioms. No vacuous statements. No toy model or replacement manifold/flow.
- No `[I.Boundaryless]` on W, and no dimension gate.
- Conditional = a Core theorem with the named missing Prop as a hypothesis; it is not completion.
- Std3 only (propext, Classical.choice, Quot.sound) across ALL owned declarations, private/generated included. Reject unsafe, partial and implementedBy.
- Build with the official Lean 4.35.0 scope wrapper (`environment/build.py`, e.g. as in your native_cancel_qside_bottom scope). Preserve every failed log.
- Read others' worktrees read-only. Write only your two scopes in codex-2. Do not start or dispatch models.
- Respect the Lean memory watchdog: self-watchdog builds, and never rerun a killed gate unchanged.
- Final message: receipts, paths, residual scope. Not handle removal of all pairs, DET, product or the original theorem.
