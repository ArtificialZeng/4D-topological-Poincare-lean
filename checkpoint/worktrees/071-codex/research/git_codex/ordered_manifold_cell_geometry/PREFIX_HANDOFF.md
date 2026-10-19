# Actual manifold-stage geometry: prefix handoff

Task CX-ORDERED-MANIFOLD-CELL-GEOMETRY. Owner Codex.
Proof commit d33c7f330e01c06d538d67ff9ada77dd4050a4e2.

Import OrderedManifoldCells from this scope's objects. Namespace
LashofOrderedManifoldCells. The actual definition is
manifoldCarrier R S L order c D m =
D ∪ c''(⋃t∈previousFaces S L order m, cell R t).

Verified public conclusions: finite previous-cell image compactness, closedness
of the original M-stage, exact successor union, initial formula (also exact D
when initial cells are contained in D), final formula and coverage, inclusion
of D and monotonicity. Compactness reuses canonical isCompact_cell for finite R;
no combinatorial manifold hypothesis is required. Continuity is used only on
the original chart source, which contains all cells selected by S. The old
closed D is never asserted to be a chart image or compact.

Official Lean 4.35.0: OrderedManifoldCells-001 exit 0, zero warnings, 11 queries
using only propext/Classical.choice/Quot.sound. Exact source and receipt:
prefix-verification.json. Original canonical sources remain unmodified.

The overlap module remains a development draft until the assigned DeepSeek
DS053 OrderedCellTrace producer is delivered. It will use the actual ordered
Euclidean intersection, source injectivity and original new-cell/D disjointness.
No conditional overlap or desired intersection is counted as proved here.
No finite comparison induction, exhaustion, S2, smoothing or final Poincare
claim is made by this geometry package. No public push.
