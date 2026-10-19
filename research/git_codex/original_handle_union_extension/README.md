# CX-ORIGINAL-HANDLE-UNION-EXTENSION

Author: Codex. This is actual original-germ assembly after the separately
proved Euclidean4 chart-handle relative comparison. It supplies the next
single-handle induction step, not a global smoothing theorem.

## Exact completed statements

`import OriginalHandleUnionExtension` exposes the namespace
`LashofOriginalHandleUnionExtension` and four concrete terminals:

- `two_union_relative_comparison`
- `three_union_relative_comparison`
- `exists_two_union_extension`
- `exists_three_union_extension`

For a Hausdorff metrizable original Euclidean4-charted manifold M, a closed
old domain D, and an actual partial chart e whose source contains the original
index-two or index-three core, assume the literal set equality

```
D ∩ e '' originalCore = e '' originalAttaching
```

The outputs are a strict relative comparison from the original germs on
D ∪ e '' originalCore to those on D, with the actual Euclidean4 microbundle
differential. For arbitrary P : SSet, a prescribed regular map fD on D,
a formal map φ on the union, and its chosen comparison homotopy hOld on D,
the theorem constructs f and h on the union satisfying

```
f ≫ regularRestrictionToD = fD
h.h ≫ formalRestrictionToD = hOld.h
```

Both are literal equalities of the original simplicial maps. The second
preserves the full cylinder homotopy, not only its endpoints or homotopy class.
The source topology, original physical carriers, target, and formal model are
unchanged. The differential is a topological microbundle differential.

## Construction and hypotheses

The original core image is closed by compactness of the original core,
continuity of e on its source, and the original Hausdorff hypothesis. Its
closedness is proved, not required as an added premise. The given hOld is
restricted to the actual attaching overlap. The already proved local chart
comparison then provides the new handle map and entire handle homotopy with
that exact overlap restriction. Existing actual closed-germ pasting gives
the union regular map; actual differential restriction naturality identifies
the endpoint maps; existing formal closed homotopy pasting gives the union
homotopy and the prescribed full hOld equality.

`ClosedUnionRelativeComparison` contains the reusable assembly proof and
its literal-overlap specialization. Its local comparison argument is supplied
by the proved original chart theorem in both concrete terminals. The concrete
terminals do not assume any comparison, RLP, fibration, gluing, differential
naturality, or desired extension conclusion.

## Provenance and validation

The local original index-two/three Euclidean4 chart comparison is consumed
from root's `chart_handle_comparison/EuclideanChartHandleComparison.lean`.
Existing `RegularClosedSSet.exists_unique_union_map` and
`FormalClosedSSet.exists_union_homotopy` are consumed without reimplementation
or producer recompilation. The actual geometric model sources and attaching
sets come from the original higher-handle modules.

The mathematical source is the usual closed-domain single-handle extension
step in Lashof's regular/formal comparison argument. This is an explicit
assembly of this project's already formalized original definitions and
local comparison, not a separate literature theorem asserted as an axiom.

Two new modules compiled with official Lean 4.35.0, no warnings/errors. All
six public declarations have explicit axiom queries containing only
propext, Classical.choice, Quot.sound. Final exact commands, source digests,
compiler output, and consumed producer identity are recorded in
`author-verification.json`. Failed exploratory receipt 001 is preserved
locally but is not accepted evidence. This is author verification; an
independent assembled milestone review is separate.

## Remaining mathematical work

These terminals require an actual handle chart and its exact old-domain
intersection. They do not construct the global decomposition, perform the
finite/countable iteration, pass from compatible germ data to a global
regular map, or prove global smoothing, Casson standardness, DET, or Poincaré.
