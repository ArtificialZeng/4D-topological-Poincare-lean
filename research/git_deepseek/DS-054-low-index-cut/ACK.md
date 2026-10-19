# DS-054 ACK

Task: `coord/dispatch/deepseek-low-index-cut/` (integration `bf7d0c8d`), exclusive scope
`research/git_deepseek/DS-054-low-index-cut/`.  Owner: existing DeepSeek Desktop, `agent/deepseek`.

Obligation: for the original complexes `S`, `L`, the actual order `e : Fin n ≃ ↥(S.faces \ L.faces)`
monotone in cardinality, construct the actual finite low-index prefix `m` with `m ≤ n`,
`∀ i, i.val < m ↔ (e i).val.card ≤ 4`, and the exact original formula
`previousFaces S L e m = L.faces ∪ {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4}`.  The enumeration and
`previousFaces` are not changed; no `hSR`/`hLS`, manifold, top-dimensional-coverage or comparison
hypothesis is added; the empty order is handled.

Explicitly out of scope: no claim that all selected faces have cardinality ≤ 4, no generic order
library, no chart geometry or comparison proof (root owns DerivedCellRelativeComparison and the
manifold carrier).  Only the DS-054 scope plus ACK/handoff; no full rebuild, new worker, reinstall,
restart or push.
