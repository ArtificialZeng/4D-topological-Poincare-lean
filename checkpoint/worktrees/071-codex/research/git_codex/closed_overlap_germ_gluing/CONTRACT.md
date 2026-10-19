# CX-CLOSED-OVERLAP-GERM-GLUING

Owner: Codex. Scope is exclusive. Status AUTHOR_COMPILED_CANDIDATE. All stated local targets are proved.

Precise target for closed X,Y in a normal source M: original regular germs
f near X and g near Y, whose actual restrictions to X ∩ Y are equal, admit
one unique actual uniform germ G near X ∪ Y restricting exactly to f and g.
The same target is required for the actual formal ambient tangent germs.
No global overlap agreement is assumed: it is produced from original germ
equality. Then lift to arbitrary simplicial maps and full compatible
homotopies, providing strict pullback behavior for the original restrictions.

Consumer: higher-index (2/3) whole attaching comparison by overlapping closed
covers. This task does not repeat index-one comparison and does not assume
the desired relative comparison.

Reuse: Mathlib IsClosed.nhdsSet_inter_eq is the existing normal-separation
input; no new separation theorem is claimed. Existing actual regular open
pasting, formal BundleMapRepresentative.exists_pasting, and the previously
proved union extensionality are reused. New scope alone may be modified.

Validation: official Lean4.35 scoped builds, original statements, standard
axioms only, source hashes and immutable proof/handoff commits. Global
Poincare theorem is not declared proved.

## Delivered exact terminals

- `LashofRegularClosedGluing.exists_unique_union_germ`.
- `LashofFormalClosedGluing.exists_unique_union_germ`.
- `LashofRegularClosedSSet.restriction_isPullback` and
  `LashofFormalClosedSSet.restriction_isPullback`.
- The respective `exists_unique_union_map` and `exists_union_homotopy`.

For the two germ theorems the sole compatibility input is equality of the
original restrictions on X ∩ Y. X and Y are closed, M is normal, P is an
arbitrary topological space. The formal theorem additionally uses the original
topological additive model E and original charted-space structures on M,Q.
The full homotopy maps, not merely their endpoints, agree on the overlap.
There are no supplied gluing, comparison, lifting or equivalence premises.

Validation and attribution: see `author-verification.json` and `README.md`.
No index-two or index-three comparison, smoothing, or Freedman theorem is
claimed by this local delivery. Formal semantic cross-review is pending the
assembled milestone; author compilation does not block downstream development.

Differential compatibility is discharged by
`LashofDifferentialClosedGluing.differential_gluedGerm`,
`exists_compatible_union_maps`, and `exists_compatible_union_homotopies`.
These use the original actual differential and its existing spatial restriction
naturality, with its existing compact-Hausdorff parameter and metrizable source
conditions. They do not establish weak-equivalence descent.
