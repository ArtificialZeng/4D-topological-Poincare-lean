# DS-025 claim record

Task: `coord/tasks/DS-025-TOP-CELL-SHELL.md` (integration `4dc9143e`), obligation key
`s2.actual-top-cell.supported-shell-to-trace-neighborhood`.

Owner: DeepSeek Desktop.  Worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
Target: `LashofTopCellShellContract.TopCellShellContract E` (Codex `fb48d515`, integrated `07955103`).

Contract read in full (`Contract.lean`, `CONTRACT.md`), plus the witnesses:
`EdwardsKirbyExpandedDerivedChart.exists_all_index_open_chart`,
`LashofNormChartBridge.exists_round_protected_expanded_chart`, `roundCore`, `roundAttaching`,
`RoundFactors`, `exists_radial_compression_supported`,
`exists_homeomorph_extension_of_compact_moved_closure`.

Accepted corrections: the shell conjunction is for `H` = the ambient extension of the INVERSE of the
radial compression; `H` is built through the real open chart (`source = univ`), not from the closed
pair; `ce0de718` step 3 (closed ball to closed cell as an `OpenPartialHomeomorph` with source `univ`)
is withdrawn.  Scope: only `research/git_deepseek/DS-025-top-cell-shell/` and the DS025 handoff; no
DS011/DS024 edits, no Codex source edits, no HandleData/generic induction/horn/Kan duplicate.
