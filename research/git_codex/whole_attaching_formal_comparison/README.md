# Original whole attaching formal comparison

Task CX-WHOLE-ATTACHING-FORMAL-COMPARISON, Codex author candidate.

## Actual result

`LashofOriginalOneHandleComparison.exists_original_relative_comparison`
retains the original `LashofHandleContract.handleCore` and the entire original
`LashofHandleContract.attaching`, with source and target Euclidean4. For every
original simplicial parameter K, original regular attaching map f₂, original
formal core map φ₁, and specified full homotopy h₂ from df₂ to φ₁ restricted to
the attaching set, it constructs f₁ on the original core and h₁ from df₁ to φ₁.
Both equations are exact: f₁ restricts to f₂, and h₁.h restricts to h₂.h.
The latter preserves the whole chosen homotopy map, not only its endpoints.
There is no requested comparison, equivalence, RLP, or filler assumption.

The second terminal theorem
`LashofWholeAttachingDifferential.original_attaching_differential_homotopy_equivalence`
constructs an inverse and both genuine homotopies for the actual differential
on the entire attaching trace. Its two component equivalences are the already
proved actual thin-disk results, not full-dimensional replacements.

## Proof architecture and semantics

1. `FormalTotalOpen`: the actual total-space coordinates keep the original
   parameter, spatial base point and physical tangent point. Spatial inclusion
   is an open embedding of the real pullback total spaces.
2. `DisjointOpenPasting`: continuous maps paste on a disjoint open cover.
3. `FormalUnionExt`: two actual uniform formal restrictions determine the
   original union germ. The agreement source is an actual open union containing
   the entire zero section, uniformly over the original parameter.
4. `FormalDisjointRepresentatives`: paste the actual formal representatives.
   The source is the union of open images of the two original sources; values,
   section, projection, continuity and fibrewise injectivity are proved.
5. `FormalSeparatedGerms`: normal separation and actual representative rebasing
   provide existence and uniqueness over arbitrary disjoint closed carriers.
6. `FormalSeparatedSSet`: uniqueness proves all original parameter reindexing
   equations. Original arbitrary simplicial maps and whole homotopies paste.
7. `WholeAttachingDifferential`: the actual regular/formal differential square
   and both actual component inverse homotopies assemble over DS042's exact
   negativeTrace ∪ positiveTrace = attaching equation.
8. `OriginalOneHandleComparison`: instantiates existing `GeneralComparison`
   (Lashof comparison, printed p.306 in the project's Aarhus source) using
   the already proved actual regular and formal restriction fibrations.

The formal restriction fibration was located by the separate packet agent;
it is reused from 2d7ba6eb, not re-proved. DS042 and DS043 geometry remains
DeepSeek-authored. New formal pasting and comparison assembly is Codex work.

## Verification and limits

See author-verification.json for exact source hashes, final numbered logs,
actual commands and all 21 public axiom queries. Eight modules compile under
official Lean 4.35.0 with zero warnings and only standard Lean axioms. Old
failed development attempts and diagnostic API probes are preserved separately;
they are not accepted proofs. Frozen inherited banks were not rebuilt.

This closes the actual local **one-handle** relative comparison with Euclidean4
target. It does not assert other handle indices, arbitrary manifold-target
comparison, global smoothing, Casson standardness, DET, or the Poincare theorem.
The next consumer must specify whether it needs a source-chart transport of
this one-handle result or further handle indices / relative parameters.
Independent semantic acceptance of this assembled milestone remains pending.
