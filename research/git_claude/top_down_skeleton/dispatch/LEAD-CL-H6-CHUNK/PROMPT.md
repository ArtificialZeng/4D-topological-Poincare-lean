# LEAD-CL-H6-CHUNK (lead: Claude Opus 5.5, 2026-11-13): §10 H6 — one exchanged chunk's collared topological cancellation product (design and statement freeze)

You are Claude (Fable 5.2), working as a design author under the lead of the Lean 4.35.0 formalization of Freedman's
proof of the 4-dimensional topological Poincaré conjecture (Freedman 1982, J. Differential Geom. 17, §10, pp. 435–451).
Non-interactive run: nobody answers questions; when blocked, write `HANDOFF.md` and stop. You were given this task because it is
on the critical path to the final theorem and no Codex worker could state it without inventing definitions.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk`. Everything else on this machine is read-only.
  No Git commands that change state, no installs, no network, no environment or configuration edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Caps 240 s / 8 GiB per module: split modules.
  Environment prepared and tested: `dev/probe/Imp.lean` imports `Section10SkeletonTargetR3`, `RequestBridgeTarget`,
  `CompactBlockStageCore`, `ProperExhaustionProduct` (run 003 exit 0). The relative cancellation chain (RC/MW/LB/RI, scope
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_relative_cancellation_assembly` and siblings) lives in a DIFFERENT
  overlay family and CANNOT be imported here (a mixed probe fails); read its sources as reference and design the H6 statement so a
  later bridge can bind it.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Every audit you write must walk the constant closure of every delivered root and throw on any
  unknown constant (Lean 4.35's `collectAxioms` silently skips unknown constants).
- Three strikes: three failed official builds or fifteen failed probes per module, then stop that module and record why.
- The original theorem is INCOMPLETE. DESIGN task: definitions, frozen statements, honest instances, a proof DAG. Do not claim deep existence.

## Where it stands (read in this order)
1. `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey/ROWS_STATE.md`, rows 12–13 and "Cross-row consistency findings"
   (the single next statements to freeze; finding 6: post-Whitney chunks are TOPOLOGICAL; requiring an inherited smooth inclusion at H6
   changes the theorem; an arbitrary continuous carrier/face record is not intrinsic manifold/collar certification).
2. `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/SKELETON_R3.md` and `source/Section10ActionR3.lean`,
   `Section10SkeletonTargetR3.lean` (`WhitneyActionR3`, `CancelledChunksR3`, `RemainingGeometryR3`, `H6TargetR3`); its review
   `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/REVIEW.md` §3 item 5 and `MAP.md`.
3. The request bridge `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_request_bridge` (N-indexed post-pass towers).
4. RC output (reference): `C : SublevelSpace g (c₃ + C₃.scales.b/4) ≃ₜ C₂.scales.cut.lowerSet`, preserving each physical end, one deep
   threshold, off-Z agreement; it does NOT supply an exchanged chunk's lower/side product marking.
5. Consumers downstream: `CompactBlockStage` (BG: `CompactBlockCharts`, `ActualCompactBlockCharts p U`, `stage_marked`) and
   `ProperExhaustionProduct` (PE); the terminal `Poincare4D.TopChainTerminal.OwnRealizationBlockCharts`.
6. The one-triad contract R3 (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_contract_r3`) and two new findings:
   its review (`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_review_triad_r3/REVIEW.md`, MAJOR for §10 readiness) and a
   compiled corner obstruction (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair/REPORT.md`: smooth
   characteristic 3-cells cannot be immersive at a foot/free-face corner attached inside the 2-handle's free face).

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: the intrinsic TOPOLOGICAL chunk interface — a compact topological 5-manifold-with-boundary carrier inside the SAME `W U`
   (closed embedding, explicit faces lower/upper/side with collars as topological embeddings, no smooth inclusion required), the
   provenance data tying it to the chosen `WhitneyActionR3` and original handle data, and the marked cancellation product
   (a homeomorphism to `lower × unitInterval` fixing the lower face and the side marking). Cite Freedman page/line for every field.
2. Freeze `OneChunkTarget.lean`: `oneChunkProductTarget` (one chunk, from the SAME action and request data, with actual faces/collars and
   the marked conclusion) and `finiteChunksTarget` (finite iteration over the chunks of one action, sharing seams), plus the H6→H7
   interface `chunkTrajectoryBridgeTarget` (from certified chunk products to `ActualCompactBlockCharts`-shaped data: shared-face
   identifications, unique bottom marks, at most two chunks per trajectory, interval normalization). Official compile;
   `TARGET_FREEZE.sha256`. Sanity module: the interface is inhabited by an honest product chunk `P × [0,1]` with empty action, and one
   deliberately false variant (e.g. demanding a smooth inclusion after the move) is rejected by an archived probe or a compiled refutation.
3. `PROOF_DAG.md` down to leaves: for each leaf its statement, existing lemma names (RC/MW/LB/RI, BG, PE, request bridge), size, and
   whether a weaker prover can do it from a precise statement. Mark what depends on H1–H5.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`.
Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
