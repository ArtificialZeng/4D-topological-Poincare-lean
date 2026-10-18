# CX009 — resource-limited transfer of explicit cusp construction

Owner: Codex, branch `agent/codex`, worktree
`/Users/zeng/Lean4D-worktrees/codex`.
State: IN_PROGRESS, new independent write scope
`research/git_codex/radial_cusp_producer/` only.

The exact data, four mathematical conclusions, intended original-space
consumer, source attribution, no-hidden-premise requirements and acceptance
criteria are those of DS009 at contract commit
`29c8eca0cf85596453af496c3ba1d19a1597b48e`. The selected explicit formula is

```lean
T x = c + λ * Real.exp x.1 + ‖x.2‖ ^ 2
G x = (T x, (w (T x) / Real.sqrt (1 + ‖x.2‖ ^ 2)) • x.2)
```

For `λ>0`, continuous positive `w`, and the actual
`E3 = EuclideanSpace ℝ (Fin 3)`, prove full-domain open embedding, properness
on the whole closed halfspace, the stated width/height bounds and exact
center. This is the permitted Mathlib `univUnitBall` option, not an abstract
chosen map. A generic helper must include the actual compiled E3 instance.

Dependencies: existing elementary exponential, ball homeomorphism and proper
map results, exact source/compiled-object provenance. The normal-tube role
comes from Lashof pp.308–309; this explicit formula is a new elementary
construction, not a quote from that paper. The route and inverse are in
`research/git_codex/euclidean_end_tube_producer_plan/`.

See `coord/handoffs/DS-009-client-round-limit-and-codex-transfer.md` for
the verified execution blocker and preserved authorship. DeepSeek does not
concurrently own this writable scope. This is not a countable-family proof.

Proof commit: pending. Official Lean build/all-owned strict standard-three
audit: pending. Independent semantic/kernel review: pending. Integration:
pending. Stop and report a precise failed obligation after a bounded attempt;
do not replace this producer by more conditional wrappers.
