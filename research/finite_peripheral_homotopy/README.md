# Actual finite-kink peripheral homotopies

This frozen source works for every finite kink number, including zero, and
arbitrary independent signs. It uses only canonical modules from the verified
407-module checkpoint. The namespace is
`Poincare4D.FinitePeripheralHomotopy`.

## Actual geometry

`outerMark_not_mem_core` proves that any nonzero normal value on the original
outer marking avoids the image of the whole actual finite-kink core. The
proof uses the complete actual push-off/core source-pair classification: a
crossing could only start at a source center, whereas every such center is
strictly inside the source disk. No core-complement membership is assumed.

`peripheralParallel sign α` is the literal map

```
θ ↦ outerMark sign ((circleCoordinate n).symm θ, (α θ).val)
```

into `CoreComplement sign`. It is a closed embedding by the actual outer
marking injection and its unchanged first coordinate. The input
`α : C(loopCircle, PuncturedDisk normalRadius)` can have any nonzero value
at source zero.

`peripheralHomotopy` is an explicit joint lift of a genuine normal-coordinate
homotopy. Its entire time/angle formula is stated in
`peripheralHomotopy_apply`: the original outer base coordinate stays fixed,
the normal value is the actual value of the supplied homotopy, and the image
stays in the complement of the whole core. Equal native normal winding
constructs the required normal homotopy through the existing free-loop
classification, without a shared target basepoint or positive-real phase
condition.

## Actual field boundaries and counts

`fieldBoundary` applies this construction to the actual boundary values of a
bounded continuous source-disk field. `fieldBoundary_apply` proves it is
exactly the outer-boundary restriction of `fieldPush`, as a curve in the actual
core complement; `isClosedEmbedding_fieldBoundary` gives its closed embedding.
These statements require the normal bound, continuity, and nonvanishing on
the outer boundary, not a chosen desired winding value.

`fieldBoundaries_homotopic_of_count_eq` treats two fields satisfying the
existing finite regular whole-hole-constant hypotheses. Their nonzero hole
values may differ, as may their initial boundary radii and phases. Equality
of their actual specified-chart counts implies equality of actual boundary
normal winding by `FiniteBoundaryWinding`, hence a genuine homotopy of their
boundary parallels in the actual core complement.
`fieldBoundaries_homotopic_of_zero_counts` is the explicit both-zero corollary.

Only this implication is proved. There is no converse classification of
arbitrary ambient-complement homotopies, ambient isotopy, arbitrary ambient
intersection invariant, or preferred-framing conclusion.

## Verification

`source-freeze.json` records the one final proof hash and all 14 public
declarations. `verify.py` freshly compiles the complete source with official
Lean 4.35.0, checks all public axiom queries, and compares the complete actual
import-header source/config/provenance hashes before and after. The exact
terminal result and commands are in `evidence/verification.json` and the
query file is `evidence/AxiomAudit.lean`.

An independent review is required before integration. No canonical or earlier
frozen research source was edited.
