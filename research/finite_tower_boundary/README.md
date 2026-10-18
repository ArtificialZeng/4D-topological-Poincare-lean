# Literal compatible boundaries on every actual finite linear plumbing stage

Both proof sources are frozen:

| Source | Public declarations | SHA256 |
|---|---:|---|
| `CompatibleAdjunctionTransfer.lean` | 3 | `d0ed224715b653737275eaa004ccf243052fd8c7a3394be09f5e5a55f49ba487` |
| `FiniteTowerBoundary.lean` | 23 | `b359e051499d8c3aa047e11273aff729c36829314f3669892cd2490fd17b1a35` |

There are 355 proof-source lines. No canonical, original reference, or older
research source is edited. All imported geometric inputs are frozen canonical
modules. The existing `FiniteActualTower.Linear.Stage` recursion and its
quotient topology are used literally; they are not rebuilt.

## Compatible common-open-adjunction transport

`Poincare4D.CompatibleAdjunctionTransfer` strengthens the existing genuine
open-adjunction chart comparison to retain **whole-source** normal-zero
identification with explicit marked subsets.

The two compared adjunctions have a common child and an actual common open
parent piece. Their branch maps commute with the actual attaching maps.
The inputs `BC`, `BX`, `BY`, and `K` are literal subsets, with the explicit
three trace-membership equivalences. `hmatch` states that the two actual
open parent embeddings pull `BX` and `BY` back to the same subset. These
are ordinary set equations, not a target boundary atlas or a target manifold
assertion. `mapped_mem_iff` proves marked quotient membership agrees on
**every** representative of the actual common adjunction.

`exists_compatible_chart_cell` transports each already proved compatible
chart of the concrete model through the actual two open embeddings, keeping
normal-zero identification over the entire new source. The full
`exists_compatible_chart` also covers parent points away from the attaching
image using old parent charts. The off-trace subset relation `houtside`
accounts for deleting marked interiors. Every target quotient point is
classified by actual quotient representatives and attaching coherence.
No target chart, coverage, or compatibility assertion is a constructor field.

## Actual finite-stage sets, before the chart induction

The namespace `Poincare4D.FiniteActualTower.Boundary` defines only the literal
sets recursively:

```
physicalBoundary sign 0 = original block boundary

keptParent sign n = physicalBoundary sign n \
  (Linear.attachingMap sign n '' markInterior)

physicalBoundary sign (n+1) =
  childInclusion '' keptChild (sign (n+1)) ∪
  step sign n '' keptParent sign n
```

Here `markInterior` is exactly `‖normal‖ < normalRadius`, and `keptChild`
removes that same strict interior of the child's original outer mark.
Attaching-edge points are retained.

`openChild_mem_boundary_iff` is a genuine natural-number induction independent
of the chart construction: the existing last-child open embedding pulls the
literal stage set back to the original block boundary on its whole domain.
The actual protected next mark lies in that open piece, so every next mark
belongs to the old boundary. Injectivity of its actual parametrization then
shows that the **retained** trace condition is exactly
`‖normal‖ = normalRadius`. The child trace condition is the already proved
physical one-step formula. These prove:

* `keptParent_trace_iff` and `lastInclusion_succ_mem_boundary_iff`;
* `step_mem_boundary_iff` for the entire old parent;
* `preimage_physicalBoundary`, the complete disjoint-sum quotient preimage;
* `common_parent_mem_iff`, the exact marked-set relation on the common open
  piece needed by the generic chart transport.

All statements are about actual recursively defined subsets, not about a
putative manifold boundary supplied as an input.

## Complete actual finite compatible atlas

`exists_compatible_chart sign n x` is another real natural-number induction.
Its base is the already proved complete compatible block atlas. At the
successor, the old parent's induction charts and the actual two-block
physical-boundary charts are fed into the generic theorem. Every set and
trace premise of that theorem is discharged by the preceding actual-set
lemmas; the two open embeddings and all injectivity/closed-range premises
are the already proved real finite-tower maps.

Only after pointwise chart existence is proved are `boundaryChart` and
`boundaryChartedSpace` selected. `boundaryChart_compatible` retains the
normal-zero equation at **all points of each entire source**.
`isBoundaryPoint_iff` and `manifoldBoundary_eq` identify Mathlib's boundary
of this actual atlas with the literal recursive subset. `isManifold_zero`
provides the corresponding C⁰ manifold-with-boundary instance.

`isClosed_physicalBoundary` is proved directly from this actual compatible
open cover and continuity of the normal coordinate. It does not misuse
Mathlib's C¹-only chart-independence/closed-boundary theorem for a C⁰ atlas.

For the actual open sequential-system construction, the useful endpoint is

```
step_boundary_iff_of_not_mem_attachingMap sign n x hx :
  Linear.step sign n x ∈ physicalBoundary sign (n+1) ↔
  x ∈ physicalBoundary sign n
```

where `hx` means `x` avoids the **whole** next attaching image. Thus the
actual step preserves and reflects this boundary on the open stage piece
used by that separate infinite-system construction.

The result concerns every finite **linear one-child signed** plumbing tower.
It does not supply multiple independent kink markings, required handle
framing, a smooth atlas, a Casson-handle standardness theorem, or the final
four-dimensional Poincare theorem. Infinite topology is a separate consumer.

## Reproducible official gate

Run `python3 research/finite_tower_boundary/verify.py` from the workspace root.
Official Lean **4.35.0** freshly checks both complete sources in dependency
order, then the complete consumer body and **all 26 public axiom queries**.
All source logs are empty; all stages exit zero with zero warnings. Only
`propext`, `Classical.choice`, and `Quot.sound` occur.
All **3,395 actual source dependencies**, plus toolchain and dependency
configuration, retain identical **3,397 before/after hashes**. Exact commands,
environment, queries, raw logs, and hashes are in `evidence/verification.json`
and neighboring files.
