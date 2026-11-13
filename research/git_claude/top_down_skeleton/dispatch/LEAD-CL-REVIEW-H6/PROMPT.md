# LEAD-CL-REVIEW-H6 (lead: Claude Opus 5.5, 2026-11-13): independent review of the frozen §10 H6 chunk targets

You are Claude (Opus 5.5), an independent REVIEWER under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, J. Differential Geom. 17, §10, pp. 435–451). Non-interactive run:
nobody answers questions; when blocked, write `HANDOFF.md` and stop. You did not write the reviewed package; judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h6`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment or configuration edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch; archived) and `python3 environment/build.py <Module>`
  (official, for compiled check modules). Environment tested: `dev/probe/Imp.lean` imports `TopChunkTarget`, `OneChunkTarget`,
  `ChunkTrajectoryBridge`, `OneChunkReductions`, `OneChunkSanity` and `DifferentialGeometry.Topology.InvarianceOfDomainManifold`
  (run 001 exit 0). Caps 240 s / 8 GiB. Prefix your module names with `RevH6`.
- Keep tool outputs small (no output above 8 KB; `grep -n`/`sed -n` ranges of at most 60 lines).
- No `sorry`/`admit`/`sorryAx`/new axioms in compiled check modules. At most fifteen failed probes per check topic.
- Label every claim **COMPILED** (receipt or run id) or **ARGUED**. Write `HANDOFF.md` early and update it after each question.

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk` (author Claude Fable 5.2; accepted by the lead's gate
`AcceptH6OneChunk` only for `chunkTrajectoryBridgeTarget_holds`, `h6ToH7Target_holds`, `oneChunkProduct_of_cancellation`,
`Sanity.inheritedCarrierVariant_false`; commit `4c2b522cf` on `agent/claude-q`): `SPEC.md`, `PROOF_DAG.md`, `REPORT.md`, `HANDOFF.md`,
frozen `source/TopChunkTarget.lean` (`TopCertificate`, `CancellingPresentation`, `cancellationProductTarget`) and
`source/OneChunkTarget.lean` (`ExchangedChunk`, `oneChunkExchangeTarget`, `oneChunkProductTarget`, `finiteChunksTarget`, `Itinerary`,
`chunkTrajectoryBridgeTarget`, `h6ToH7Target`). Context: the §10 skeleton R3
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/SKELETON_R3.md`, `source/Section10SkeletonTargetR3.lean`),
the rows survey (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey/ROWS_STATE.md` rows 12–13), the terminal consumers
`CompactBlockStage` / `ProperExhaustionProduct`. Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. `cancellationProductTarget` (the topological cancellation of one 2/3 pair on a marked collar): is it TRUE as stated? Check SPEC §3's
   argument leaf by leaf (PROOF_DAG C1–C5). Note the lead's decision for C3: invariance of domain is available as
   `DifferentialGeometry.Topology.InvarianceOfDomainManifold` (compile one probe confirming the dimension-4 instance applies to
   `Z.lower`'s charts). Any field of `CancellingPresentation` that a genuine cancelling pair cannot satisfy? (COMPILED derivation of
   `False` if so.)
2. Honesty of `TopCertificate` (topological manifold-with-boundary certification: half-space charts with boundary exactly the faces,
   neat corners, collars): sufficient for the downstream BG/PE consumers and for H7? Too weak (e.g. charts not required to cover)?
3. `Itinerary` (antecedent of the proved bridge): is it a faithful formulation of "every product line meets at most two chunks" with
   bottom marks and time windows, or does it assume the conclusion? Check the two fields the author flags as resting on Diagram 10.6
   (`side_eq`, `unique`) against the printed text as far as the local text allows.
4. `oneChunkExchangeTarget` as an open port depending on H1–H5: correctly scoped, not vacuous, not trivially false?
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, `HANDOFF.md` path.
