# Exact common graph and primitive admissible-diagram initialization

Sources: `formal435/Poincare4D/LocalReplacementCommonGraph.lean` and
`formal435/Poincare4D/AdmissibleDiagram.lean`.

## Exact common graph

`gluePreimageHomeomorph_graph` proves that exact graph identities on two
mutually separated base pieces glue to an exact graph identity on their
entire union. The actual source and target maps are continuous. The relation
respects their base values, which forces every related pair into the same
piece; the previously proved left/right pointwise gluing formulas then give
both implications of the exact graph identity.

`localReplacementCommonHomeomorph_graph` applies this to the actual
replacement relation and the constructed common-part homeomorphism over
`C ∪ (A ∩ U)`. Its inputs are the actual cell map `j`, its boundary equation,
the old protected exact graph, base compatibility, boundary singleton fibers,
and the concrete support/separation conditions. The whole common graph and
whole common homeomorphism are not assumed. Fullness of the old relation is
not needed for this graph-only argument.

## Primitive diagram

`AdmissibleDiagram X Y Z` records:

* actual homeomorphisms of all three metric spaces with the standard `S⁴`;
* actual maps `r` and `s`, continuity and surjectivity;
* an actual closed relation, fullness of both projections, and base equality;
* sigma-compactness, explicit flat neighborhoods, and nowhere density of the
  three intrinsic singular parts `Sing r \ Sing s`, `Sing s \ Sing r`, and
  `Sing r ∩ Sing s`;
* their three pairwise mutual closure-separation conditions;
* an actual common-part homeomorphism and its exact relation graph.

The structure has no shrinking-step, replacement-existence, or limit-existence
field.

`AdmissibleDiagram.initial` constructs this data for a continuous surjection
`f : S⁴ → S⁴` whose singular values have the explicit flat-neighborhood
condition and are nowhere dense. It takes `r = f`, `s = id`, and the actual
graph of `f`. Sigma-compactness of `Sing f` is derived from the compact source.
The identity has no singular values; consequently the common inverse-image
spaces are actually empty and their unique homeomorphism is constructed.

This initializes the diagram under the stated singular-value assumptions.
It does not yet provide finite shrinking, global iteration, or the original
four-manifold recognition theorem.

## Verification

`lake build Poincare4D.AdmissibleDiagram` succeeded on Lean 4.35.0-rc3,
3399 jobs, no warnings or errors. The combined audit queries both graph
theorems, the structure and constructor, all 22 primitive field projections,
the sphere abbreviation, and all six initialization declarations: 33 queries
in total. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
Both sources contain no `sorry`, `admit`, new axiom, `opaque`, or `unsafe`
declaration.

`build.json` records exact command, version, and decisive source hashes.
Actual verification output is in `build.log`, `AxiomAudit.lean`, `axioms.log`,
and `axioms.json`. Existing modules and the main aggregate were not edited.
