# LEAD-CL-REVIEW-S10R4 (lead: Claude Opus 5.5, 2026-11-13): independent review of the §10 H2 export rebased on triad R4

You are Claude (Opus 5.5), an independent REVIEWER under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, §10, pp. 435–451). Non-interactive run: nobody answers questions;
when blocked, write `HANDOFF.md` and stop. You did not write the reviewed package; judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_s10_export_r4`. Everything else is read-only.
  No Git commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch; archived) and `python3 environment/build.py <Module>`
  (official check modules). Environment tested: `dev/probe/Imp.lean` imports `S10R4ExportTarget`, `S10R4Export`, `S10R4ExportSanity`,
  `S10R4OldExportObstruction`, `Section10SkeletonTargetR3` (run 001 exit 0). Caps 240 s / 8 GiB. Prefix modules with `RevS10`.
- Small tool outputs (no output above 8 KB). No `sorry`/`admit`/new axioms in compiled checks. At most fifteen failed probes per topic.
- Label every claim **COMPILED** (receipt or run id) or **ARGUED**. Write `HANDOFF.md` early.

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_section10_export_r4` (author Claude Fable 5.2; committed `8f96f299d` on
`agent/claude-q`): `PLAN.md`, `REPORT.md`, `HANDOFF.md`, frozen `source/S10R4ExportTarget.lean` (`CanonicalPresentationR4`,
`PresentationExportR4`, `ChunkProvenanceR4`, `BlueprintR4`, `Bexport4`/`Xexport4`, `BhandleTrace4`, open Props `chunkExportTarget`,
`chunkProvenanceTarget`, `emptySideTarget`, `classToTailTarget`, `ExchangedBoundaryIdentificationTargetR4`, `H2ExportTargetR4`),
`S10R4OldExportObstruction.lean` (`old_export_corner_germ_false`, conditional on `CornerGerm`), `S10R4ExportSanity.lean`.
Context: triad R4 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_contract_r4`, `ADAPTER_GAPS.md`), the triad R3 review
(`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_review_triad_r3/REVIEW.md` §3: four consumer obligations), the §10
skeleton R3 (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/source/Section10CanonicalR3.lean`,
`Section10SkeletonTargetR3.lean`).

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. Faithfulness: does `CanonicalPresentationR4` (one closed embedding of the final space into `W U`; earlier stages through the triad's
   characteristic inclusions) carry everything the old export gave its consumers, minus only the corner tangents? List any old field
   silently dropped that a consumer reads.
2. Do the open Props state the four review obligations (typed adapter, chunk embeddings with provenance, empty side, class-to-tail basis)
   and the exchanged-boundary identification honestly — not vacuous (one COMPILED non-vacuity check where possible), not disguised
   assumptions? The author flags three readings resting on the blank Diagram 10.6 (`in_tail`, `slab_faces`, the subspace in
   `classToTailTarget`): assess them from the surrounding text.
3. The conditional obstruction: is `CornerGerm` a reasonable chart-level hypothesis that an honest old record of a cancelling pair would
   satisfy (ARGUED), i.e. is the old export really unusable for handles? Is the move to R4 justified even without the unconditional transfer?
4. Re-indexing: the author says only `Section10CanonicalR3.lean` reads inside the old export and everything else (skeleton, request
   bridge, H6) needs re-indexing by `BlueprintR4`; `RemainingGeometryR3.blueprint` must be restated. Check this by grep; list every file
   and line that must change.
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, `HANDOFF.md` path.
