# DS-026 — original shell ambient isotopy

Root-approved continuation of completed DS025, not a repeated shell proof.
Owner: existing DeepSeek engineer, `/Users/zeng/Lean4D-worktrees/deepseek`,
`agent/deepseek`. Preserve all existing files and current work. ACK this task
in Git; if an equivalent current draft exists, report and reuse it.

## Exact target and scope

Prove `topCellShellIsotopy E :
LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E` as stated in
this packet's `Spec.lean`. The proposition itself was checked separately;
that is not a proof. Original manifold/derived-cell/trace/open-V inputs stay
unchanged. Produce actual `Ht : I → E ≃ₜ E`, joint continuity of both Ht and
its inverse, identity at0, all-time same-cell preservation, endpoint shell
inclusion, one compact support inside the original cell interior and one
open whole-trace neighborhood fixed for every time. No given isotopy input.

Write only `research/git_deepseek/DS-026-top-cell-isotopy/` and a short DS026
handoff. Do not edit DS025, other agents' sources or the registry. Use the
single coherent DS025 import environment saved in `environment.json`.
The new source may import the packet's compiled `Spec`; do not silently
replace the original contract by a weaker copy. Avoid old scratch imports.

## Reuse and proof route

Frozen DS025 proof: `71be4ba955ca12bc3626d7279f736defa861f7a9`, original
`TopCellShell.lean` SHA `e94bf94efc039f0d747f05adbb32279d3fc6eaf856c721d411276b530fb43148`.
Its author build already permits development use; do not wait for another
full-library review or redo radial norm estimates.

Read only that main source, its handoff, this packet and the exact needed APIs:
`DifferentialGeometry/Topology/Homeomorph/Alexander.lean`
(`Homeomorph.alexander_trick`) and
`DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean`
(`exists_homeomorph_extension_family_of_isOpenEmbedding`). These are under
the existing stable435/differential-geometry reference checkout, read-only.

Conjugate the actual chosen DS025 H through its global-source open chart.
Exterior fixation implies chart-target invariance; prove it, do not assume it.
Use the actual trace identity neighborhood and compact sphere to get b<1
such that the model map fixes every norm≥b point. Apply the already proved
Alexander trick and the already proved parametric compact-support extension.
Retain the chosen endpoint H (prove endpoint equality), then inherit the
original shell inclusion. A detailed route is in the adjacent
`deepseek-top-cell-shell/NEXT-CANDIDATE.md`; no repository census is needed.

Consumer: the source-isotopy comparison left open in the original
`top_cell_shell_contract/FiniteHandleConsumer.md`, Lashof printed p305.
Codex owns formal germs/differential. Do not duplicate those modules.
Do not require shell inclusion at all times (it need not hold at0), and do
not claim an old g defined only on V is defined along every intermediate Ht.

## One precise correction to the latest extra consumer

`99ce9398` is valid as a theorem about `IsLocalHomeomorph f`, but its handoff
incorrectly identifies that with the project's regular-family assumption.
Actual `LashofHandleContract.lean:24–27` requires
`IsLocalHomeomorph (fun z => (z.1, f z))`, not `IsLocalHomeomorph f`.
Thus it is not yet the actual parameter-family consumer claimed there.
Preserve its proof and correct the description in the next handoff. No
new long wrapper task is requested: when consuming a regular family, use
its total map and the product homeomorphism. Do not impose the stronger
evaluation-map hypothesis on the original input.

## Delivery

One bounded actual attempt; retain concrete WIP/error if blocked. Compile
only new sources with official4.35 and query terminal transitive axioms
(standard three only). Commit exact source, concise command/log/receipt,
then handoff with the real commit SHA and residual boundary. No repeated
old-library census. Stop this scope at the terminal or first precise
obstruction; root supplies the next distinct task. S2 and Poincare remain
open formalization goals, not open mathematical conjectures.
