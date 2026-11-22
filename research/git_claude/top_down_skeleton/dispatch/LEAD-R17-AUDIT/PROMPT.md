# LEAD-R17-AUDIT — what is verifiably proved in ledger rows 5–7, 4 and 12–13, and what exactly remains

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r17_residual_audit`
- Module prefix `RAU`; namespace `Poincare4D.RAU`. HARD TIME BOX: 120 minutes; final message by minute 115.
- The scope's environment is the accepted master-frame environment (`codex-2/research/git_codex/lead_h7_first_seam_r16/r4`)
  plus your own `objects/` (the lead's import probe passed: `dev/probe/LeadImport.lean`, run 001).

## Direction

The project's progress ledger has 16 rows. For six of them — 38% of its weight — the recorded percentages are NOT
EVIDENCE: no statement of what remains was ever written, and the lead's totals built on them were wrong. The human paused
the project over this. Your task is to replace those percentages by facts: for each row, which accepted theorems exist,
which input of the proof they are supposed to feed, whether that connection is COMPILED, and the exact Lean statement of
every gap. No percentages, no adjectives; names, files and compiled terms.

The rows (the human's wording; old percentages shown only so that you know what is being checked):

| # | Module | Weight | Old figure |
|---|---|---|---|
| 5 | Finite Casson stages, marked attaching pairs | 7% | 85% |
| 6 | Original disks, caps, finite general position | 6% | 97% |
| 7 | Normal tubes, orientation, Whitney framing preparation | 8% | 99% |
| 4 | Morse, level bands, countable attachment on the same W | 8% | 70% |
| 12 | Actual 2/3-handle finite geometric cancellation | 5% | 55% |
| 13 | Proper infinite cancellation and product on the same W | 4% | 20% |

Work them in THIS order (5, 6, 7, then 4, then 12, 13). Depth before breadth: a row is finished only when every consumer
input it should supply has a verdict. An unfinished row is reported as unfinished.

Where the proof's demands are written: the master frame
`Poincare4D.H345.poincare_of_all_named_leaves_R4 : H9Target` (module `H345MasterR4`, note
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/MASTER_R4.md`) and the frames under it —
checkpoint `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261121-checkpoint/CHECKPOINT.md` §4 lists each
frame's reduction theorem and leaf file (H1, H2, H3, rows 3–4 = ledger row 8, row 10, row 11, H6–H7, terminal). Where the
rows' accepted work is indexed: the obligation register
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_obligation_register/` — `COUNTS_20261121.md` (rows 5, 6, 7
have ONE entry each, status UNKNOWN; row 4: 2 proved, 1 design-open; row 12: 1 proved, 1 frozen-open; row 13: 6 entries),
`REGISTER_20261121.md` (entries tagged "Ledger N"; `grep -n 'Ledger 5'` etc.), `OBLIGATIONS.md`, `THEOREM51_ROWS5_8.md`,
`CRITICAL_PATH.md`. Accepted sources are in `/Users/zeng/Lean4D-worktrees/integration/research/` (each scope has its own
`environment/environment.json`). The register is a snapshot by another model: a starting index, not evidence.

## Targets

**T1 — per row, INVENTORY.** The top theorems accepted for the row: fully qualified name, module, scope path, and a
`#check` of each in the environment where it lives (probe output saved under `dev/`), with its axioms. Say for each whether
it is about the ACTUAL object of the proof (the manifold/W/tower produced from the hypotheses of `poincare_4d_topological`,
through which producer) or about a model, a finite stage, or an arbitrary input structure (then: is that structure inhabited
by the actual object — producer named — or CONDITIONAL / VACUOUS / UNKNOWN).

**T2 — per row, CONSUMERS.** Which hypothesis, leaf or structure field of the frames is the row supposed to produce? Give
the exact Lean name and file of each such consumer input (for rows 5–7 look at the inputs of ledger row 8 and row 10 and of
H3/H4: the pinned tower, `smoothStageTarget_holds_nov18`, the stage/tower structures, `MeetingR4`, `CassonExtensionLeaf`,
the Whitney framing inputs; for row 4 at H1's anchored realization and level/band data; for rows 12–13 at H2's
cancellation rows B2/B3/C/D and at H6–H7).

**T3 — per pair (row output, consumer input), a VERDICT with evidence:**
- CONNECTED — a compiled term turns the row's theorem into the consumer input. Name the existing one, or compile it now
  as a theorem in `source/RAU….lean` (official build). Without a compiled term the verdict is at most CLAIMED.
- GAP — state the missing statement EXACTLY: as a compiled `def … : Prop` in `source/RAU….lean` when both sides load in one
  environment (use a nested scope with another base environment if needed), otherwise as exact text plus the import
  conflict that prevents compiling it (that conflict is itself a residual: staging work).
- ORPHAN — an accepted theorem no consumer uses; say whether something superseded it.
- UNKNOWN — could not be determined in the time; say what to read next.

**T4 — the deliverables.** `RESIDUALS.md` (one table per row: output, consumer input, verdict, evidence file:line or module);
`COUNTS.md` (per row: accepted top theorems; CONNECTED; CLAIMED; GAP; ORPHAN; UNKNOWN — integers only); the `RAU` modules;
`HANDOFF.md`. In `RESIDUALS.md`, end each row with the list "to close this row one must prove: …" as named statements.

## Boundary conditions of this lane

- This is an AUDIT: you prove no geometry. The only theorems you build are connection terms (T3 CONNECTED) and the only
  definitions are gap statements. Gap statements are `def … : Prop` — never `axiom`, never a `theorem` with `sorry`.
- Evidence standard: a verdict cites a compiled object (`#check` probe output, an official receipt) or a file and line.
  A document saying "proved" is not evidence; neither is a name that merely sounds right. If two documents disagree, the
  compiled object decides, and you record the disagreement.
- Do not estimate percentages, effort or dates, and do not rank the rows. Do not propose a proof plan beyond the list of
  named statements.
- Do not re-audit rows 8, 10, 11 or H1–H7 themselves (their leaf ledgers exist); you only read their INPUTS as consumers.
- Reading is wide in this lane, so the machine rule matters most here: no scan of a worktree root; search the register
  first, then named scope directories only.
- Final message, first line: `DONE` if all six rows have complete verdict tables, else `NOT DONE` with the finished rows.
  Then one line per row with the six integers of `COUNTS.md` and the number of named statements needed to close it.
