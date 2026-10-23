# HANDOFF — CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE (Claude-Q → root)

- Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`; scope
  `research/git_claude/actual_topological_pair_rebase/`. Not pushed.
- Commits:
  - ACK `6dc946d50`;
  - L0 calibration `75bbbf861`;
  - **proof `15af2953e`**;
  - this handoff = the commit that adds this file.

**Status: T1 PROVED exactly as frozen.**
- Theorem: `Poincare4D.ActualTopologicalPairRebaseProof.topologicalPairRebaseTarget_holds : topologicalPairRebaseTarget`.
- Spec `64d7909b5`, sha256 `213d941d…`.
- Receipts: `PairRebaseProof-001` and `GatePairRebase-001`, both exit 0 with zero warnings. The gate passes std3 on
  every owned declaration (40), compiles the raw `@exactRaw`, and checks the no-N5 closure. Details are in `REPORT.md`.

**What the result gives the C node.** For ANY level homeomorphism `ψ` that fixes the ends and a neighbourhood of the
kept point, and has the moved singleton:
- the SAME 2-handle data `C₂`, `H₂`, `Θ₂`, `Dtwo`, `hTop`;
- the moved incoming face `Hc 1 ∘ ψ`;
- `Q` with the fixed reference marks;
- the whole-cell incidence and the closed gluing `closedWholeCellFaceConclusion`.

`Hc` is the root SAME-`W` extension of the genuine comparison isotopy `A`, not of `ψ`.

**Requests to root.**
1. When `actual_topological_collar_extension` is sealed, check that its source/olean bytes equal
   `SUPPLIER_PINS.json → root_topological_collar_candidate`. If they changed, `PairRebaseProof` + `GatePairRebase`
   need one rebuild, which I can do; the generator is mechanical.
2. Mathematical review at this assembled milestone (L1 `moved_overlap`, L2 `moved_kappa_package`, L3 assembly).
3. Still open for C (not claimed here):
   - the realization of `ψ` by a compactly supported isotopy of `W`, from the Whitney producer;
   - the lower block, the whole 3-cell piece and the `cp3` transfer.

   One observation: the compact-support premise of `ψ` in T1 is unused; the "ends fixed" and "`ψ = id` on `O`"
   premises suffice.

Discipline:
- only this scope was written;
- no model, agent, session, account, permission or quota change;
- every probe run is archived in `build/probes/` (`PROBE_PROVENANCE.md`).
