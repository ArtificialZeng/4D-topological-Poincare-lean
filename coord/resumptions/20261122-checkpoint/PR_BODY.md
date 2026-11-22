Title: Checkpoint 2026-11-22 (round 17): project paused — theorem INCOMPLETE; ledger 46%, H1 98%

**`poincare_4d_topological` is INCOMPLETE.** This pull request publishes the lead's checkpoint of 2026-11-22; the project
is paused on the human's instruction. It is a record of the state, not a request to merge into `main`.

- Head `claude/latest-checkpoint-20261122`: two snapshot commits of the `integration` branch on top of the previous
  checkpoint `claude/latest-checkpoint-20261116` (the base); 74,988 files added, 6 modified. Two files over GitHub's
  100 MB limit are left out; the commit messages name them, and they stay in the local history.
- Read first: `coord/resumptions/20261122-checkpoint/CHECKPOINT.md` (status, what was proved, the lead's decisions, open
  work by lane, restart steps).

| Module | Done | Basis |
|---|---:|---|
| Weighted ledger (16 rows) | 46% | 59% before the audit re-based rows 4–7 and 12–13; row 8 went 25% → 27% |
| H1 | 98% | all four improvements closed; the assembly of `H1Target` and the master wiring are open |
| H2 | 20% | layout R2 adopted and A2 re-proved; A3 reduced, not closed |
| H3–H5 | 10% | H3 statements R5F proposed, not final |
| H6–H7 | 40% | unchanged |

Round 17 (2026-11-22, 4 h 49 min): 20 worker runs, 17 acceptance gates passed. Closed without hypotheses: H1 improvement 4
(`I4V.i4GeometryWR22_holds`), H1 improvement 3 (`I3W.i3GeometryW_holds`), the stage supplier of ledger row 8 and both
pinned inhabitants of its geometry record, A2 on the new H2 layout. Every gated proof is free of `sorry` and uses only
`propext`, `Classical.choice`, `Quot.sound`.

Not in this pull request: pull request #1 (`codex/verified-checkpoint-20261119`, same base), Codex's archive of
author-compiled packets, which the lead has not gated.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
