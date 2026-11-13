# LEAD-CL-H1-DESIGN (lead: Claude Opus 5.5, 2026-11-13): §10 H1 — the five improved-end invariants and protected exchanges (design and statement freeze)

You are Claude (Fable 5.2), working as a design author under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, J. Differential Geom. 17, §10, pp. 435–451, especially the improvement
of ends before the blueprint). Non-interactive run: nobody answers questions; when blocked, write `HANDOFF.md` and stop. You were given
this task because it is the first open node of the critical path (H1 → H2 → H3 → H4 → H5 → H6 → H7) and no worker has specified it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment or configuration edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official; receipt in `build/`) and `python3 dev/probe/run.py
  dev/probe/X.lean [X.olean]` (probe; iterate there first). Caps 240 s / 8 GiB per module: split modules. The environment is the lead's
  UNIFIED environment revision 2 (both overlay families; every accepted scope up to round 12 importable; `dev/probe/Imp.lean` imports
  `Section10SkeletonTargetR3`, `Section10ControlR2`, `OriginalRealizationTerminal`, `OneChunkTarget`, `RequestBridgeTarget`, run 001
  exit 0). Prefix your modules with `H1`. Only official receipts in `build/`.
- Keep tool outputs small (no output above 8 KB; `grep -n` / `sed -n` ranges of at most 60 lines). Write `HANDOFF.md` FIRST and after
  every deliverable (an API error ended two earlier design sessions before they wrote anything).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Audits walk the constant closure of every root and throw on unknown constants.
- Three strikes: three failed official builds or fifteen failed probes per module, then stop that module and record why.
- The original theorem is INCOMPLETE. DESIGN task: definitions, frozen statements, honest instances, a proof DAG.

## Where it stands (read in this order)
1. `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/SKELETON_R3.md` (H0, H1 rows; line ~85 "progressive
   exchanges remains an unproved H1 construction, not a buffering fact") and `source/Section10ControlR2.lean` (`ImprovedEndsR2`, the five
   controls), `source/Section10SkeletonTargetR3.lean` (`H1TargetR3`), `source/Section10Geometry.lean` (`ImprovedEnds`).
2. The skeleton review `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/REVIEW.md` and `MAP.md` (H1 row:
   "Construct neat progressive exchanges preserving all five controls").
3. The original realization and its proper end control: `OriginalRealizationTerminal` (`OriginalRealization U`, `R.exhaustion`,
   `R.realization`), the rows survey `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey/ROWS_STATE.md` row 13 (selected
   tails, `selected_closed_controlR3`, `blueprint_selected_tailR3`), and the accepted compact-carrier adapter
   (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_compact_carrier_stage`, `compactCarrierStageTarget_holds`).
4. Downstream consumers that fix what H1 must output: H2 export on triad R4
   (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_section10_export_r4`, `BlueprintR4`, `ChunkProvenanceR4`) and H6
   (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk`, `PROOF_DAG.md` branch T: T2 needs `ImprovedEnds.cofinal`).
Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: what H1 is in Freedman (page/line for each of the five improved-end invariants and for the protected/progressive exchange),
   what `ImprovedEndsR2` and `H1TargetR3` currently say, and every gap between them (fields that are conclusions in disguise, missing
   provenance from `OriginalRealization`, missing protection of earlier exchanges).
2. Freeze `H1Target.lean`: the H1 producer statement(s) from the SAME `OriginalRealization U` (no arbitrary input class), with the output
   record exactly as H2 (`BlueprintR4`/`ChunkProvenanceR4`) and H6 T2 consume it; split into bounded sub-targets (one per invariant and one
   for the exchange step) with an assembly reduction. Sanity module: the outputs are inhabited in the trivial case you can honestly build
   (e.g. a realization with no critical points, if one exists in the library), one deliberately false variant rejected.
3. Prove the assembly reduction (sub-targets ⇒ H1) if it is at most ~500 lines; `PROOF_DAG.md` down to leaves with sizes, existing lemma
   names, and which leaves a weaker prover can do from a precise statement.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`.
Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
