# LEAD-R18-SCOUT-RESIDUAL — read-only scouting for the lead: cheap ledger connections, H6–H7 and Row 11

Round 18 (lead: Claude, 2026-11-25). You are a SCOUT: you read and you write ONE report file. You prove nothing.

## Boundaries (hard)

- NO Lean: do not run `lean`, a probe, a build or any compiler. NO edits to any existing file. NO git command that
  changes state. NO network, browser or sub-agent tools.
- You write exactly one file: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r18_scout_residual/SPEC.md` (create the directory if it is missing). Nothing else, anywhere.
- Read only the paths named below and files they explicitly point to. No whole-worktree scans: never run `find`,
  `grep -r`, `rg` or `ls -R` on `/Users/zeng/Lean4D-worktrees` or on a worktree root; search inside the named directories
  only (`grep -n PATTERN <dir>/source/*.lean | head -40`).
- No single tool output above 8 KB (`| head -40`, `sed -n` ranges of at most 60 lines).
- Every directory named `lead_r18_*` is off limits, except the ones named in this brief.
- Time box: 40 minutes, hard. Write `SPEC.md` early and improve it; an incomplete file is better than none.
- Quote exact Lean names and types from the `.lean` sources, not from prose. If something is unclear or a file is
  missing, say so in the report rather than guessing. Do not present a plan or a guess as a fact.

## Why

The lead is about to hand out many INDEPENDENT proof tasks in parallel. For that the lead needs, per open statement: its
exact Lean name and type, where it lives, what it needs as input, whether that input exists today, and whether the
statement itself has ever been attacked. Your report is the raw material for those briefs.

## Read

Background: a residual audit counted, for the ledger rows 5, 6, 7, 4, 12, 13, how many "consumer connections" from each
row's accepted theorems to the master frame are COMPILED (row 4: 3 of 6; row 5: 3 of 10; row 6: 2 of 7; row 7: 3 of 6;
row 12: 2 of 4; row 13: about 1 of 4). It named gap statements, residual statements, three bridges of the rows' own
(`rawStageComparisonTarget`, `CorrectedRequestRead`, `GPL.Global.globalDiskTransversalityTarget`) and "staging gaps":
accepted modules that were simply not on the master frame's `LEAN_PATH` (for example the H1 improvement I5 and the H2
layout). TODAY the frame H1 was closed and assembled in one environment with the master frame:
`Poincare4D.H1A.exists_anchored_h1Target`, `ownH1LeavesR22_holds`, `poincare_of_named_leaves_R4_h1_closed` in the ACCEPTED
scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c/u1` (you may read its `source/` and
`HANDOFF.md`).

- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r17_residual_audit/RESIDUALS.md` (286 lines; per row:
  T1 inventory, T2 consumers, T3 verdict table, gaps) and `HANDOFF.md` there if present;
- `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/MASTER_R4.md` (the master frame R4, its
  hypotheses, the open leaves of H6–H7);
- `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row11_frame_r16/continuation6/LEAVES_ROW11.md` and
  `NONVACUITY.md` (Row 11: 10 open leaves).

## Write to `SPEC.md` (at most 140 lines)

1. For each of the rows 4, 5, 6, 7, 12, 13: the connections that are NOT compiled, each with the accepted theorem (exact
   name, module, scope path), the consumer it should feed (exact name, module) and the audit's reason — classified as
   (S) staging only: both sides exist and a short adapter theorem in a common environment would connect them;
   (B) needs one of the three bridges; (L) needs an open leaf of another lane (name it); (M) the two statements do not
   match (say how).
2. The (S) connections ordered by how cheap they look, with the adapter statement the audit proposes if it gives one, and
   which of them became possible specifically because H1 is now closed in a common environment with the master frame.
3. The three bridges: the exact statement of each (constant, file), what the audit says is missing, whether it is a
   self-contained task.
4. H6–H7: the 6 open leaves of `MASTER_R4.md` with exact types and inputs; which are independent of each other.
5. Row 11: of the 10 open leaves, which could be worked on independently now (inputs available), per the two documents.
6. Every decision the documents ask the lead to take, verbatim, with file and line.

## Final message

At most 12 lines: the path of `SPEC.md`, how many items it lists, and the three facts the lead should read first.
