# CX009 — resource-limited transfer of explicit cusp construction

Owner: Codex, branch `agent/codex`, worktree
`/Users/zeng/Lean4D-worktrees/codex`.
State: MERGED (scoped L1 acceptance), independent write scope
`research/git_codex/radial_cusp_producer/` only.

The exact data, four mathematical conclusions, intended original-space
consumer, source attribution, no-hidden-premise requirements and acceptance
criteria are those of DS009 at contract commit
`29c8eca0cf85596453af496c3ba1d19a1597b48e`. The selected explicit formula is

```lean
T x = c + scale * Real.exp x.1 + ‖x.2‖ ^ 2
G x = (T x, (w (T x) / Real.sqrt (1 + ‖x.2‖ ^ 2)) • x.2)
```

For `scale>0`, continuous positive `w`, and the actual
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

The scalar is spelled `scale` in Lean; the earlier mathematical glyph lambda is reserved syntax and is not a valid binder. This is a spelling correction, with no change to the formula, hypotheses or conclusions.

Accepted update: proof `37131dd3a26770c901e50756acda07e544dc4d8c`; independent peer `3c5afb3cbe0c6677b6ff4b35ae86402f24071ede`; actual integration acceptance `6ae6d9d3203ef49dca89b1f6d7366fcdae2c28fa`. Independent fresh3/all86 and integration fresh1/all25, zero diagnostics and strict std3. Earlier pending lines describe the initial contract; this exact receipt supersedes their status only.
