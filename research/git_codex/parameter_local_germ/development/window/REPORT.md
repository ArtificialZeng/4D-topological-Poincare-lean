# Fixed compact model window — author handoff

Implemented exactly NOTES §3 in the actual Codex worktree source
`CompactModelWindow.lean`, namespace `LashofParameterLocalGerm`.

`W₀` is the genuine open set
`{x | 9/16 < |x 0| ∧ |x 0| < 15/8 ∧ ‖transverse x‖ < 7/4}`.
The actual public consumers are:

- `W₀_le_collar : W₀ ≤ LashofHandleContract.collar`;
- `closure_W₀_subset_collar : closure (W₀ : Set Euclidean4) ⊆ collar`;
- `isCompact_closure_W₀ : IsCompact (closure (W₀ : Set Euclidean4))`;
- `closure_D₂_subset_W₀ : closure (LashofInitialPatch.D₂ : Set Euclidean4) ⊆ W₀`;
- `closure_W₀_bounds`, the three non-strict coordinate inequalities on closure.

The margins are proved numerically from closed coordinate bounds. Compactness
uses the actual head/transverse Euclidean homeomorphism and the product of a
compact real interval with a compact Euclidean closed ball. The corresponding
old coordinate-box and D₂-closure bound helpers are private, so this file proves
its small private versions rather than illegally naming private declarations.
It does not redefine D₂. The intended factorization compact set is the whole
closure W₀, ensuring the factorization equality holds on the whole W₀ and hence
M₁∩W₀, not merely near attaching.

There is no canonical SampleCollarRegions module in the checked worktree.
The sole import is the original flat `SampleCollarRegions` identity consumed
by CX-001. Its exact source SHA is `e311b7341fc8a046c6e5470535f653d81d138c4684c448c0198e1c239f0a1ec5` (actual worktree
copy and selected legacy source match); its selected author-fresh object and
SHA are in verification.json. That module is reused with its provisional /
author-verified status explicitly retained. This new gate does not upgrade
SampleCollarRegions or its downstream CX-001 prerequisites to peer acceptance.
Older accepted caches are read-only reused; no old closure is rebuilt.

Official Lean4.35.0: entire actual source exit0, no diagnostics. Native
collectAxioms/safety checks passed every 23 owned declaration,
including private/generated, with 6 public names; only
propext/Classical.choice/Quot.sound. Actual loader has 6384
modules, and the own module resolves to the local window/objects output.
The first audit attempt encountered an old shallow Lean namespace; its log is
retained. Placing the official native Lean root before the old accepted prefix
fixed this mechanical namespace issue without changing any mathematics.

Source SHA: `9766fd2922ba22d8d6dceadd57740137de546aa39206ec504096cf5fd73b70ca`.
Environment: `development/window/environment.json`.
Object: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/parameter_local_germ/development/window/objects/CompactModelWindow.olean`.
The source hash stayed fixed during the final gate. This is author evidence,
not an independent peer acceptance. No Git operation or other mathematical file
was modified. Full CubicalIndexOneHandleInput remains a separate obligation.
