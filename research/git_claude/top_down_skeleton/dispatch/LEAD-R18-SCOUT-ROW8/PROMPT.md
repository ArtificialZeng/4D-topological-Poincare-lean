# LEAD-R18-SCOUT-ROW8 — read-only scouting for the lead: the contract rows of Row 8 and the B5 decision

Round 18 (lead: Claude, 2026-11-25). You are a SCOUT: you read and you write ONE report file. You prove nothing.

## Boundaries (hard)

- NO Lean: do not run `lean`, a probe, a build or any compiler. NO edits to any existing file. NO git command that
  changes state. NO network, browser or sub-agent tools.
- You write exactly one file: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_scout_row8/SPEC.md` (create the directory if it is missing). Nothing else, anywhere.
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

Facts: the geometry record `Poincare4D.A9X.Row3GeometryR32 Q S B` (module `A9XStatementsR32` in
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4/source/`) replaced the older record
`Row3Geometry` (revision R3). Since today it has an inhabitant on EVERY tree with a level-1 port:
`Poincare4D.A9G.generalCollarGeometryR2` and `anyTreeGeometryR2`, in the ACCEPTED scope
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_row8_gen_n` (you may read it). The contract of the row
has about 26 rows, of which 7 are counted closed.

- `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3/LEAVES_R3.md` (the contract rows), a
  `HANDOFF.md` there if present, and the statement modules in its `source/` (for example `R3CB4Initial.lean`,
  `R3CB4InitialCrossings.lean`, `R3CB5LowerGerm.lean`, the `R3CStatements*` files) — exact types;
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2/GENERAL.md` (part (b): how B4/B5 used the old
  field `core_image` and what could replace it), and `HANDOFF.md`, `SUPPORT.md` there;
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4/source/A9XStatementsR32.lean` (the
  record and the targets stated over it: `a9TargetR32`, `CapInteriorSmoothingTargetR32`,
  `ParallelCapWhitneyPairingTargetR32`, `torusCompressionBridgeTargetR32`, …).

## Write to `SPEC.md` (at most 130 lines)

1. The table of contract rows: row | exact Lean statement (constant, module file) | closed by which theorem, or open |
   stated over the OLD record `Row3Geometry` or the NEW `Row3GeometryR32` | inputs.
2. The open rows that are stated over `Row3GeometryR32` (or can be restated over it without a design decision) and could
   start NOW independently of each other — for each: the theorem to prove, the accepted modules to build on, two lines of
   mathematical content.
3. The B5 decision. Quote the old B5 statements that used `core_image` (with file and line). Explain concretely why the
   new construction cannot give literal equality near `lowerSpine D 1`. Lay out the two options of `GENERAL.md` part (b) —
   (i) target the smoothed spine `lowerSpine D 1 ∪ ⋃ a, range (E.core a)` and compose with `E.core_track`; (ii) a bend with
   compact support that tapers to depth 0 — and for each: which downstream statements would change, what would be newly
   proved. Check against the FIELDS of the record whether option (ii) is compatible with it at all (`core_off_boundary`,
   `core_track_fixed`, `bend_closed`, the fixed support `joinSupportR2`). Give a recommendation with its reasons, and
   mark clearly which parts of it you verified in the sources and which are your judgement.
4. Every decision the documents ask the lead to take, verbatim, with file and line.

## Final message

At most 12 lines: the path of `SPEC.md`, how many items it lists, and the three facts the lead should read first.
