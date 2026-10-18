# DS-003: disjoint locally finite corridors

Target statement (pinned Lean 4.35.0 / Mathlib `56a00585`):

```lean
theorem exists_locallyFinite_disjoint_open_thickenings
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    (S W : ι → Set M)
    (hS : ∀ i, IsClosed (S i)) (hLF : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hW : ∀ i, IsOpen (W i)) (hSW : ∀ i, S i ⊆ W i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U
```

Boundary: this supplies disjoint locally finite open corridors around already
disjoint closed ray images, subordinate to prescribed open neighborhoods. It
does not make rays embedded or locally flat and does not construct product
tube charts.


## Status (DS-003 second bounded attempt)

PROVED in `DisjointCorridors.lean`; compiled with official Lean 4.35.0 and audited
by `tools/lean_check.py` on the exact source.

- Main declaration: `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`
  (exact statement above, all indices retained).
- Consumer: `DisjointCorridors.exists_disjoint_corridors_of_isClosedEmbedding`
  for arbitrary locally finite disjoint closed embedding images, with prescribed
  open neighbourhoods.
- Source SHA-256: `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`.
- Receipt: `coord/milestones/DS-003-DISJOINT-CORRIDORS/20261018T120146Z/`,
  status `AUTHOR_KERNEL_PASS_PENDING_PEER`, all owned declarations use only
  `propext`, `Classical.choice`, `Quot.sound`.
- Proof uses the finite open-expansion/normal-shrinking construction in
  `REPORT.md`; no partition of unity or desired-output premise.
- Global rays/tubes remain OPEN; no embeddedness, flatness, or product tube
  chart is asserted.
