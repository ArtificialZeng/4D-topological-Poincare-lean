# NullDecomposition — build record (author work, first step of proposal `bca09740`)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Proof commit `37c5fc6a`. Model ID
`claude-opus-5-5`, effort `max`.

- Source: `research/git_claude/shrinking/NullDecomposition.lean` (90 lines), sha256 `a391b3dbf6dd063b82340e8543b6dc5be16b7990b64868ceb896dedc3975b673`. It imports
  `Theorem81Assembly` for the project's `NullFamily`.
- `leancheck.sh` (official Lean 4.35.0): exit 0, zero errors, zero warnings (`compile-run.txt`). Axioms of
  `isClosed_nullRel`: `propext`, `Classical.choice`, `Quot.sound`.
- `isClosed_nullRel (hc : ∀ i, IsClosed (E i)) (hnull : NullFamily E) : IsClosed {p : X × X | nullRel E p.1 p.2}`,
  for any metric space `X` and any index type, with no compactness assumed. This is upper semicontinuity of the
  decomposition.
- `nullSetoid E hd`: the decomposition relation is an equivalence relation for pairwise disjoint members.
- Not claimed: the quotient space, its Hausdorff and second-countable properties, metrization, the fibre law of the
  second quotient `α₂`, Theorem 8.1. These wait for root's decision on proposal `bca09740`, which also records why
  the explicit chain metric fails.
