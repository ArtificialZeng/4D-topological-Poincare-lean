# Handoff — CX-ACTUAL-INDEX-TWO-ATTACHING-TUBE-CLEARANCE

Owner: Codex, scoped worktree `agent/codex`.

## Result

- CP1 is author-compiled: the literal original index-two attaching tube and
  its original circle are smooth in their actual ambient/full-level models.
- CP2's current contract is invalid for the original zero-section circle and
  its own belt: their actual Morse values are strictly different. See
  `REPORT.md` and the Lean theorems
  `indexTwo_attaching_level_below_own_belt_level` and
  `indexTwo_attaching_circle_disjoint_own_belt`.
- No replacement proof is needed for the intended same-level belt operation:
  the real band-transported attaching sphere and actual band belt are handled
  together by `research/git_codex/actual_tube_parallel_ambient_isotopy/`,
  proof commit `7478865e6aca70062a1ad0fd0305243d04fddae6`, which consumes
  DeepSeek's compiled DS092 candidate `dc97edbe98c82878e4eb90918ad1611ce33effb6`.

## Exact build evidence

- `ActualIndexTwoAttachingTube.lean`: official 4.35.0 build exit 0, final
  receipt `build/ActualIndexTwoAttachingTube-021.json`.
- `Audit.lean`: build exit 0, receipt `build/Audit-002.json`; all seven
  printed declarations depend only on the standard three Lean axioms.
- `TASK.md` preserves the original requested scope. The CP2 mismatch is
  recorded here instead of silently rewriting that contract.

The original Freedman theorem remains incomplete.
