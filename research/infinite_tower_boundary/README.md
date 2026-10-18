# Actual boundary and interior charts of the infinite linear tower

Both new proof sources are frozen:

| Source | Lines | Public declarations | SHA256 |
|---|---:|---:|---|
| `InfiniteTowerBoundary.lean` | 124 | 17 | `9560ce7f4a25b3a1d77440d9781128e3a646a2b58b78219908b8075c932682d8` |
| `InfiniteTowerInterior.lean` | 69 | 10 | `f24186f9a1a0df9a9c54f8793627d02e017daa38d2549fa6401e694fc83c51cf` |

No old research, canonical, or original reference source is edited. These
modules consume the actual frozen infinite system from
`research/infinite_actual_tower` and the actual finite physical-boundary
induction from `research/finite_tower_boundary`.

## Literal subset and arbitrary maps

In namespace `Poincare4D.InfiniteActualTower.Boundary`:

```
openBoundary sign n = Subtype.val ⁻¹' finitePhysicalBoundary sign n

physicalBoundaryLimit sign =
  ⋃ n, (system sign).incl n '' openBoundary sign n
```

`step_mem_openBoundary_iff` uses the genuine finite-stage theorem on the
actual open-stage domain, which avoids the whole next attaching trace.
`map_mem_openBoundary_iff` proves preservation **and reflection** for every
system map `k≤ℓ` by induction on `ℓ`, using the actual system composition
law and its proved successor-map equation. It assumes no abstract boundary-
preserving sequential-system field.

`incl_mem_physicalBoundaryLimit_iff` handles the full quotient saturation.
If a point represented at level `n` lies in an image from some other level,
`Quotient.exact` supplies an actual common later level with equal system-map
images. The preceding arbitrary-map equivalences transport the finite
boundary membership in both directions. Its result is the exact equation

```
(system sign).incl n x ∈ physicalBoundaryLimit sign ↔
  x.val ∈ FiniteActualTower.Boundary.physicalBoundary sign n
```

`preimage_incl_physicalBoundaryLimit` is the corresponding whole-subset
preimage equality. `isClosed_physicalBoundaryLimit` then follows directly
from the **actual quotient topology** (`SeqSystem.isOpen_iff_incl`) and the
proved closedness of each relative finite boundary. No C¹ boundary theorem
is used.

The `OpenStage` restriction matters. The whole compact stage contains its
next marking's strict interior, which becomes interior after the next
gluing. Therefore this module does **not** assert that `wholeInclusion`
preserves every point of the whole old boundary. Its boundary preimage is
instead the finite retained parent subset: this follows from the inclusion
criterion at level `n+1` composed with `stageToOpen`, and the proved finite
`step_mem_boundary_iff`. The union defining the limit boundary deliberately
uses the actual open stages, not the untrimmed whole-stage boundaries.

## Actual compatible H4 atlas

Every limit point has an actual open-stage representative. An already proved
finite compatible chart is restricted to that open stage, then transported
through the actual open inclusion into the actual sequential quotient.
The exact inclusion membership equivalence above preserves the zero-normal
criterion on the **entire** resulting chart source.

`exists_compatible_chart_limit` proves this pointwise chart existence before
`boundaryChart_limit` or `boundaryChartedSpace_limit` is selected. The
resulting `manifoldBoundary_eq` identifies Mathlib's boundary of this atlas
with the literal subset `physicalBoundaryLimit`. `isManifold_zero` gives
its actual C⁰ manifold-with-boundary instance. No atlas or coverage result
for the desired boundary structure is an input field.

## Actual Euclidean atlas on the open interior

In namespace `Poincare4D.InfiniteActualTower.Interior`, `Space sign` is exactly
the complement of the proved limit boundary. Its inclusion into the limit
is an actual open embedding.

For an interior point, the compatible half-space chart has nonnegative
normal coordinate by its codomain, and that coordinate is nonzero by the
proved literal boundary criterion. Hence it is strictly positive. The chart
is composed with the inverse of the existing genuine exponential/logarithmic
`InteriorHalfSpace.modelChart`, whose target is the **whole strict interior**
of H4, and then restricted along the actual open interior inclusion.
`exists_chart`, `chartedSpace`, and `isManifold_zero` construct the actual
Euclidean E4 atlas and C⁰ structure. `secondCountableSpace` inherits the
already proved second countability of the actual infinite limit.

This proves local charts on the actual infinite **linear one-child signed**
quotient and its open interior. It does not identify that interior with R4,
prove a required attaching framing, construct general branching or multiple
independent kink generators, or establish Casson-handle standardness.

## Reproducible official gate

Run `python3 research/infinite_tower_boundary/verify.py` from the workspace
root. It freshly checks both full sources in dependency order with official
Lean **4.35.0**, then the complete interior-consumer body and **all 27 public
axiom queries**. All source logs are empty, all stages exit zero, and there
are zero warnings. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
All **3,400 actual source dependencies**, plus configuration files, retain
identical **3,402 before/after hashes**. Exact commands, source hashes,
environment, raw logs, and results are recorded in `evidence/verification.json`
and its neighboring evidence files.
