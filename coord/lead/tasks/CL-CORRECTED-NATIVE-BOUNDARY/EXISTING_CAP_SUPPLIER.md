# Existing actual full-cap and depth-boundary suppliers discovered

Do not duplicate these actual CLAUDE producers. DS205 found them and actually consumed them successfully; DS205 is only an API adapter, not new cap geometry. Its writer stopped after successful Main001/Consumers001 and before final audit. Root is recovering administration, not retrying mathematics.

Existing CLAUDE path: /Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace/CapBoundaryTrace.lean.
- `ActualBoundaryTrace.cap_mem_boundary_iff sign k q x`: EXACT actual `ArbitraryTree.cap sign k q x ∈ boundarySet n ↔ x∈range(cofaceParam q)` for ENTIRE closed cap, arbitrary q. No unglued condition.
- `mem_range_cofaceParam_of_normal x` and `ActualMultiChildFramed.cofaceParam_normal` identify RHS with norm(x.2)=normalRadius.
- `cap_mem_coface_iff`, `cap_base_ne` supply exact incoming/outgoing coface induction.

Existing NodeBoundaryTrace.lean same directory:
- nodeEmbedding_mem_boundary_iff for EVERY depth>=1, exact coface trace.
- region_inter_boundary, depth-zero full root boundary distinction (do not confuse root coface with whole boundary).
- forall_level_iff compares actual4D region and boundary coface relations.
Existing BoundaryQuotientEmbedding.lean may also supply residual/boundary quotient comparison; inspect exact signatures before recreating any proposed infinite boundary adapter.

DS205 actual wrapper `Poincare4D.CorrectedCapBoundary.cap_boundary` in /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-205-corrected-cap-boundary/CorrectedCapBoundary.lean already Main001+Consumers001 exit0 standard3. Root will supply final proof SHA after final audit; until then original Claude theorem is already the correct producer.

Your hard PARENT `ArbitraryTree.block sign p` (whole unfilled parent) vs literal boundary minus outgoing trace interiors remains distinct from localized filledBlock and cap. Keep target and original raw model gap. If another old source already proves the exact parent law, consume it and move immediately to the next precise original-model boundary consumer; do not wrap/count unchanged mathematics as new progress.
