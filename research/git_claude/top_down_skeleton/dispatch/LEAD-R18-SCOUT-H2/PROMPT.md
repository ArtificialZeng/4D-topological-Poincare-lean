# LEAD-R18-SCOUT-H2 — read-only scouting for the lead: the open rows of H2 on the layout R2

Round 18 (lead: Claude, 2026-11-25). You are a SCOUT: you read and you write ONE report file. You prove nothing.

## Boundaries (hard)

- NO Lean: do not run `lean`, a probe, a build or any compiler. NO edits to any existing file. NO git command that
  changes state. NO network, browser or sub-agent tools.
- You write exactly one file: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_scout_h2/SPEC.md` (create the directory if it is missing). Nothing else, anywhere.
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

Facts: on the layout R2 (`jointLayoutR2 O B X`, `jointSlabsR2`, `jointPushR2`; module `H2NA2R2` in
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit/source/`) the rows A1, A2 and A3 are proved
(A3 today: `Poincare4D.H2N.a3_on_jointR2` in the ACCEPTED scope
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_h2_a3_n`, which you may read). Row B1 on R2 is being
worked on by other sessions: leave it out.

- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/leaves2/WAVE_R31.md` (the row table); the
  statement modules under `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/` that it names
  (`H2FStatementsR31.lean`; `r2/source/H2FStatementsR2.lean`);
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_h2_a3_n/FOR_B1_B2.md`;
- for row B2: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2_chain_r16/` (its `r3b_reviewed/` and
  any `HANDOFF.md` or leaf table; modules `B2CStatementsR3b`, `B2CProductCrossingSectionsR3b`,
  `B2CA3OrderingExtensionR3b`, `B2CZeroOneCrossingSupplyR3b`): the open B2 leaves, their exact types, which are proved,
  what each needs;
- for the rows "Whole-Z orientation" (`ZOrientationR3`), E2 (`E2IncidenceR3`), B3a/B3b, C1/C2, D1/D2: only the exact
  statements and the status lines.

## Write to `SPEC.md` (at most 130 lines)

1. A table of the open rows of H2 except B1: row | exact Lean statement (constant, module file) | inputs | is the input
   available NOW on R2 (yes / needs B1 / needs B2 / needs the B and X cores / needs the labels from the lead) | status
   notes (reduced to what? flagged false, vacuous or unreviewed?).
2. The rows that can start NOW independently of B1 — for each: the theorem a worker should prove on R2 (as exact as the
   sources allow, naming the R2 objects), the accepted modules it builds on, two lines of mathematical content.
3. B2: the exact list of its leaves, which are proved, which are open, and which open ones do NOT need `Pi1Data` from B1.
4. Every decision the documents ask the lead to take (for example the height normalisation
   `H2CharacteristicHeightNorm`, the transcription of the labels), verbatim, with file and line.

## Final message

At most 12 lines: the path of `SPEC.md`, how many items it lists, and the three facts the lead should read first.
