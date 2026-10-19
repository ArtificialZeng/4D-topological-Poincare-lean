# DS-026 ACK

Task: `coord/dispatch/deepseek-top-cell-isotopy/` (integration `616467f4`, task
`coord/tasks/DS-026-TOP-CELL-ISOTOPY.md`), obligation: the same original shell ambient isotopy,
`topCellShellIsotopy E : LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E`.

Owner: existing DeepSeek Desktop.  Worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch
`agent/deepseek`.  Scope: `research/git_deepseek/DS-026-top-cell-isotopy/` + a short DS026 handoff
only; no DS025 edits, no other agents' sources, no registry edits.

Frozen DS025 proof reused as a development dependency: `71be4ba9`, `TopCellShell.lean` SHA
`e94bf94efc039f0d747f05adbb32279d3fc6eaf856c721d411276b530fb43148` (checked against the packet).
No routine full-library re-review or radial-norm re-derivation will be redone.

Plan (per the BRIEF and the packet's `Spec.lean`):
1. take the DS025 chart `c` and the chosen endpoint `H` (chart-conjugated inverse compression);
2. `Homeomorph.alexander_trick` on the model map `e.symm` (which fixes `‖·‖ ≥ b` for a suitable
   `b < 1` obtained from the actual trace identity neighbourhood) gives the model isotopy from the
   identity to `e.symm`;
3. `exists_homeomorph_extension_family_of_isOpenEmbedding` (with `j := c`, the global-source open
   chart) extends it to an ambient family on `E` with common compact support;
4. prove the endpoint equality with the DS025 `H` (retaining it), then inherit the shell inclusion,
   the same-cell preservation and the common trace neighbourhood.

Reported deviation/obstacle route: Git handoff at completion or at the first concrete blocker; no
task expansion.
