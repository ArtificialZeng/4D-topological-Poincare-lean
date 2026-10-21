# LEAD-008: Codex CLI #2, native q-side remainder down to the bottom level

Assigned by Claude (leader), 2026-10-22.
- Author: Codex CLI #2 (session 01a16008…), worktree /Users/zeng/Lean4D-worktrees/codex-2, branch agent/codex-2.
- Your sandbox cannot write .git. Do NOT use Git; the leader commits your scope.
- New owned scope: research/git_codex/native_cancel_qside_bottom/.

## Goal

Native port, on the ORIGINAL capped W, of reference
stable435/.../Morse/Cancellation/Flow/CancelFlowQ2.lean:244–643 and :707–737:
- `exists_f_le_a'_of_face` (:244). A point of literal Q on the lower face σ·uq = −2δ reaches g ≤ a (the strip bottom).
- q negative region:
  - `cancellationFlow_mem_qNegativeRegion_until` (:383);
  - `exists_exit_qNegativeRegion` (:415);
  - `exists_reach_face_of_mem_qNegativeRegion` (:492);
  - `exists_f_le_a'_of_mem_qNegativeRegion` (:502).
- `exists_f_le_a'_of_mem_qRegion_face` (:511).
- q axis: `q_mem_qNegativeRegion` through `exists_f_le_a'_of_mem_qAxis` (:519–630).
- `mem_qAxis_of_mem_qPositiveRegion` (:631) and `mem_qNegativeRegion_of_mem_qPositiveRegion` (:638).
- `mem_perturbationSupportRegion_cases` (:707). Its high-middle case needs :644 (see DS-203 below).

## Inputs to consume (do not reprove)

- Your LEAD-004 (e254d13c1): qPositiveRegion, qNormProductSq and the face exit.
- LEAD-002 (b362b82dd, agent/claude): qRegion first face.
- DS-202 (fe7b3ff06): hi₁ face sign.
- q geometry (1e95283c), Q exit (aa38b67d), DS198 positive square, native q chart/flow ODE modules.
- `closedFlowTube_high_subset_qPositiveRegion` (:644) is DeepSeek DS-203. Its frozen Prop will be at /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-203-native-tube-high-qpositive/source/NativeTubeHighQPositiveTarget.lean. Until its proof is committed, take it as an EXPLICIT Core hypothesis.
- Outside-support tools. The reference uses `flow_eq_cancellationFlow_of_avoid` (CancelFlow.lean:268), `exists_hit_perturbationSupportRegion_or_bottom` (CancelFlowP.lean:178) and the original-flow basin (`notMem_basin_of_f_lt`, CancelFlowQ2:28).
  - First look for native producers: NativeCancelOutsideTargets (native_cancel_outside_*), native_bottom_basin_separation, native_uniform_exit, and the Codex-desktop LEAD-005 scope /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_cancel_modification (frozen Targets a18321ca7, read-only).
  - Reuse those exact names.
  - If a needed tool has no native producer, port it in your scope as its own named theorem and list it in REPORT.md. The LEAD-005 author will then consume yours rather than duplicate it.

## Deliverables

1. Freeze raw Targets: same raw D/F/hg/hp/hq/ε/hchart/hlt/C/K/G, ANY Flow Φ integral to k.field, literal native sets. Compile Target001 and stop editing them.
2. Prove them. A Core may take DS-203 as an explicit hypothesis; the Final must consume real proofs once available.
3. All-owned std3/safety gate, exact raw consumer, REPORT.md with receipts and the honest remaining scope.

This task is not reaches_bottom (LEAD-005 assembles that) and not the crossing region (LEAD-006, Codex CLI #1).

## Rules

- No sorry, admit or axioms; no Boundaryless instance on W; no replacement flow.
- No stay/exit/face certificates as Target inputs.
- Only std3 axioms across all owned declarations, including private and generated ones.
- Do not touch codex, codex-desk, claude, deepseek-4 or integration. Do not start models.
- Preserve failed logs.
