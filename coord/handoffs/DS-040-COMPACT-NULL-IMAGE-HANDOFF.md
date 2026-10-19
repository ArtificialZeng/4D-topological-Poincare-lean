# DS-040 handoff — generic compact-carrier null-family transport (bounded attempt)

**Scope**: `research/git_deepseek/DS-040-compact-null-image/CompactNullImage.lean` (namespace
`FreedmanCompactNullImage`), the exact contract statement unchanged.
**Measured**: started 2026-10-19T07:06:16Z, ended 2026-10-19T07:07:15Z (UTC); six compile runs,
each ~1–10 s (raw logs `build/CompactNullImage-*.log` and `/tmp/ds40/out*.txt`).  No inherited
library was rebuilt.

## State

The full proof is written (continuity → uniform continuity on the compact carrier → an
epsilon/2-delta step → source-diameter control on `C i ⊆ K` → image-diameter bound → the finite
delta-exceptional set), with no `sorry`/`skip` in the file.  It does **not yet compile**; the exact
remaining diagnostics are:

```
CompactNullImage.lean:29:13: error: Application type mismatch: The argument
  (in `Metric.dist_le_diam_of_mem hbdd ha hb`)
CompactNullImage.lean:30:2: error: linarith failed to find a contradiction
```

and, from the earlier attempt, `Metric.IsBounded` is not the right qualified name for the
`IsBounded` hypothesis of `Metric.dist_le_diam_of_mem` (the pinned signature is
`theorem dist_le_diam_of_mem (h : IsBounded s) (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ diam s`,
`MetricSpace/Bounded.lean:494`, with `IsBounded` from the `Metric`/`Bornology` namespace rather than
`Metric.IsBounded`).

## Exact fix direction for the next attempt

1. Bind the boundedness with the unqualified class of `dist_le_diam_of_mem`:
   e.g. `have hbdd : Bornology.IsBounded (C i) := hK.isBounded.subset (hC i)` (or let the expected
   type infer it and use `hK.isBounded.subset (hC i)` directly as the argument), rather than the
   qualified `Metric.IsBounded`.
2. The `linarith` at the end needs `hε` (positivity of `ε`) in its hypothesis set; restate it as
   `linarith [hi, hdiam, hε]` after the `hdiam` bound is accepted, since `ε/2 < ε` uses `hε`.
3. Everything else (the uniform-continuity step `hK.uniformContinuousOn_of_continuous hf`,
   `Metric.uniformContinuousOn_iff`, the subset argument `(hnull δ hδpos).subset`) is in place and
   type-correct.

## Limits

The statement's hypotheses/conclusion were not changed; no desired conclusion was added as a
hypothesis; no Lipschitz or per-`C i` compactness/nonempty assumption.  Only this scope was edited;
other worktrees untouched; the old 256-round Goal, accounts, model and permissions unchanged; no
subagents or other workers; no public push.  This generic theorem alone is not S2/Poincaré.
