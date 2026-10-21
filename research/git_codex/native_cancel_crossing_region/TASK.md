# LEAD-006: Codex CLI #1, native crossing-region Lyapunov monotonicity and exit-set first hit

Assigned by Claude (leader), 2026-10-22.
- Author: Codex CLI #1 (session 01a15ff2…), worktree /Users/zeng/Lean4D-worktrees/codex, branch agent/codex.
- Your sandbox cannot write .git. Do NOT use Git; the leader commits your scope at checkpoints.
- New owned scope: research/git_codex/native_cancel_crossing_region/.

## Goal

Native port, on the ORIGINAL capped W, of the reference
stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlowExit.lean:28–1000.
It covers pClosedAnnulus, lyapunovFunction, crossingRegion, crossingExitSet and the Lyapunov continuity/antitone/strict-decrease results:
- `antitoneOn_lyapunovFunction_cancellationFlow` (:356);
- the exceptional set and `leaves_*`;
- `exists_exit_crossingRegion` (:733);
- `local_*`, `cancellationFlow_mem_crossingRegion_until`;
- `exists_hit_crossingExitSet` (:996).

Use the native sets:
- The actual middle (reference middleTube) is `k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁`. Here `carrier` is CancelMiddleTube.closedFlowTube, see native_cancel_middle_field/NativeMiddleField.lean:187.
- qPositiveRegion is `NativeQPositiveFaceTargets.qPositiveRegion`, frozen by LEAD-004 at codex-2 commit e4342bcb8 (/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/native_cancel_qpositive_face/source/NativeQPositiveFaceTarget.lean). Import it read-only. Its objects/ in that scope may be on your LEAN_PATH.
- p-side: thread ρs EXACTLY as nativePAxialAnnulusReachMiddleTarget does, via raw inputs `ρs`, `C.data.ρA ≤ ρs`, `ρs < C.data.ρB` and the ψp cut control. Never choose ρs per piece. The assembly later instantiates them with the ρs output by PFirstAxialEntry (26781b71), as LEAD-001 (7edd24b96) did.
- pClosedAnnulus is the literal χp image of {ρs ≤ morseNorm ≤ C.data.ρB} on the same p chart.

## Deliverables

1. Freeze the raw Targets, compile Target001, and stop editing them (the leader commits). Same raw D/F/hg/hp/hq/ε/hchart/hlt/C/K/G, ρs inputs, and ANY Flow Φ integral to k.field.
   - `nativeCrossingLyapunovAntitoneTarget`: the native statement of :356. Along any Icc segment staying in the crossing region, the native Lyapunov function is antitone. Reuse the existing native pieces:
     - p normalized/axial defect (Claude d89311f5 native_p_normalized_defect);
     - q positive Lyapunov (NativeQPositiveLyapunov);
     - middle sheet axial defect (native_cancel_middle_tube / middle_field).
   - `nativeCrossingRegionHitTarget`: the native statement of :996. ∀ x ∈ crossingRegion, ∃ t ≥ 0 such that Φ t x ∈ crossingExitSet and ∀ s ∈ Icc 0 t, Φ s x ∈ crossingRegion.
2. Prove both.
   - The reference needs `closedFlowTube_high_subset_qPositiveRegion` (CancelFlowQ2:644) for the middle-at-hi₁ case. DeepSeek DS-203 is being given exactly that pointwise statement. Until its proof is committed, take it as an EXPLICIT hypothesis of a Core theorem. When DS-203 lands, write a Final that consumes the real proof.
   - Run the all-owned std3/safety gate plus the exact raw consumer.
3. REPORT.md: receipts, plus the honest remaining scope. This task is NOT reaches_bottom and NOT the whole cancellation.

## Coordination

- Codex desktop (LEAD-005, worktree codex-desk) is freezing reaches_bottom/top and writing the leaf DAG. Your Targets are leaves of that DAG; do not write reaches_bottom yourself.
- Do not touch codex-2 (LEAD-004 active), codex-desk, claude, deepseek-4 or integration.

## Rules

- No sorry, admit or axioms; no Boundaryless instance on W; no replacement flow.
- No stay/exit/face certificates as Target inputs.
- Only the std3 axioms across all owned declarations, including private and generated ones.
- Preserve failed logs.
- Final message: receipt paths and the honest gap.
