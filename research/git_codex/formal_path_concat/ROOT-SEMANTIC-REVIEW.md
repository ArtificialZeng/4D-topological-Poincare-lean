# Scoped root semantic review — genuine formal path pasting

Result: PASS. Root is not an author of `FormalPathConcatenation.lean`
(`677d272693f737b335b0f091878bd1710ee7c8aa8174f737913a1cb995c01180`)
or `FormalConcatSeam.lean`
(`c57ebabcf03d228634753c04bd1d62183d46aa5381a8be428bc716635ab5540b`).
Authors: corridor_peer and its seam helper; DeepSeek authored the immutable
DS028/DS029 inputs identified in `INPUTS.json`. Root contributed prior shared
pasting infrastructure and task corrections, disclosed here.

The overlap is the literal middle-time seam, homeomorphic to the original
parameter space P. Its left rescaling is time 1 and its right rescaling is
time 0. Thus the supplied endpoint equality gives the actual agreement source
needed by finite closed pasting; it is not falsely applied at half-time.

The proof retains the original endpoint agreement's one common spatial open
neighborhood, lifts its whole-section open source to the ambient parameter
space, and instantiates the already proved finite closed-cover pasting theorem.
Its output is an actual BundleMapRepresentative, including fibre injectivity.
Both entire half-cylinder germ equalities, not merely endpoints, are proved.
Exterior endpoints follow from their actual time maps. Time reversal directly
uses DS029; no duplicated substitute reversal theorem is imported.

The final quotient has the original FormalGerm carrier. No compactness of P,
closedness of X, existence of a desired glued family, or path-composition axiom
is assumed. Choice selects a representative only after its existence is proved.
No naturality of this arbitrary choice is claimed.

Successful receipts `build/FormalPathConcatenation-006.json` and
`build-seam/run-002.json`: official Lean 4.35, zero diagnostics in new sources,
terminal transitive axioms only propext/Classical.choice/Quot.sound. Fixed DS
sources were compiled as actual inputs; their harmless original linter warnings
are retained. This is a path-pasting module, not global smoothing or Poincare.
