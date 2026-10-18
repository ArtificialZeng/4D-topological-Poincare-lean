# DS-010 vs the consumer's stated finite-cell lemma: exact alignment

`research/git_codex/end_center_compression_review/TARGET.md` states the first missing producer:

```text
Given the same metric, E4-charted, contractible P,
a : P and a finite set S ⊂ P, produce j : E4 → P with
  IsOpenEmbedding j,
  S ∪ {a} ⊆ range j,
  IsCompact (closure (range j)).
```

and notes: "…the accepted DS007 source package has one and two steps, not an already proved
arbitrary-finite theorem; **this induction must actually be implemented**."

## Alignment

| consumer requirement | my compiled declaration |
|---|---|
| metric, E4-charted, contractible `P` | `[MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]` |
| `a : P`, finite `S ⊂ P` | `(a : M) (S : Finset M)`; also the `Set M` + `Finite` variant |
| `IsOpenEmbedding j` | `Topology.IsOpenEmbedding u` |
| `S ∪ {a} ⊆ range j` | `((S : Set M) ∪ {a}) ⊆ Set.range u` |
| `IsCompact (closure (range j))` | `IsCompact (closure (Set.range u))` |

**The induction the consumer says "must actually be implemented" is implemented**:
`exists_cell_containing_finset` does the `Finset.induction` with DS-005 at every step (not just the
DS-007 one/two-step package), and `shrink_cell` performs the actual bounded coordinate-ball
restriction (`u ∘ (R • unitBall)`, `range β = ball 0 R`, closure inside the compact
`u '' closedBall 0 R`).

So the consumer's first missing producer is discharged by
`coord/handoffs/DS-010-handoff.md`'s source (proof commits `1605fe79`, `e21dcf80`).
