# LEAD-R18-SCOUT-H3 — read-only scouting for the lead: the leaf groups of H3 (statements R5F)

Round 18 (lead: Claude, 2026-11-25). You are a SCOUT: you read and you write ONE report file. You prove nothing.

## Boundaries (hard)

- NO Lean: do not run `lean`, a probe, a build or any compiler. NO edits to any existing file. NO git command that
  changes state. NO network, browser or sub-agent tools.
- You write exactly one file: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_scout_h3/SPEC.md` (create the directory if it is missing). Nothing else, anywhere.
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

Base directory `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h3_chain_r16/agy4`:
- `LEAVES_H3_R5F.md` (the 12 leaf groups of the H3 statements, revision R5F), `FOR_MASTER.md`, `HANDOFF.md`, `CHANGES_R5F.md`;
- the statement modules in `source/` that those documents name (likely `H3YSceneR5F.lean`, `H3YStatementsR5F.lean`,
  `H3YChecksR5F.lean`, `H3YPortR5F.lean`) — the exact types of the leaf statements;
- `environment/environment.json`: only the number of `LEAN_PATH` entries.

Context: R5F is PROPOSED, not frozen, until a "B-active model package" is built (two other sessions are finishing that
today). After that the leaf groups are the open work of H3.

## Write to `SPEC.md` (at most 130 lines)

1. A table of the 12 leaf groups: short name | exact fully qualified Lean constant(s) that state it, with the module file
   | inputs (earlier leaves, objects) | what the documents say about truth and non-vacuity (attacked? inhabited on which
   model?) | dependencies on OTHER lanes (H2 rows, Row 8, Row 10, Row 11).
2. Which groups can be started independently NOW (inputs available as accepted theorems or as explicit hypotheses of the
   leaf) and which must wait; the dependency order.
3. For the 4 most self-contained groups: the exact theorem a worker should prove (copy the Lean type; name the scene or
   witness it is proved on), the files to read, and the mathematical content in two lines each.
4. Every decision the documents ask the lead to take, verbatim, with file and line.

## Final message

At most 12 lines: the path of `SPEC.md`, how many items it lists, and the three facts the lead should read first.
