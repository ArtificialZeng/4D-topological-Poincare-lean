# CX-RELATIVE-COMPARISON-ISO-TRANSPORT

Proof SHA: `70601f1a462c41c9219dfaf6fef3a0b290e495a2`.
Author: Codex / actual_boundary_rlp. Status: AUTHOR_VERIFIED.

Prepend
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/relative_comparison_iso_transport/objects`.
Import `RelativeComparisonIsoTransport`; namespace
`LashofRelativeComparisonIsoTransport`.

Terminal binder order:
`transport p q d1 d2 p' q' d1' d2' a1 a2 b1 b2 sqP sqQ sqD1 sqD2 comparison'`.
Four isos point ORIGINAL -> PRIMED. Four squares use forward hom maps:

- p≫a2.hom = a1.hom≫p'
- q≫b2.hom = b1.hom≫q'
- d1≫b1.hom = a1.hom≫d1'
- d2≫b2.hom = a2.hom≫d2'

Input and output are `StrictRelativeComparison`, the exact arbitrary-K
contract with original chosen full attaching homotopy. The return satisfies
f1≫p=f2 AND h1.h≫q=h2.h literally. No Kan/fibration/equivalence assumptions
were added. Root will fill the primed input with the actual already-proved
OriginalTwoHandleComparison / OriginalThreeHandleComparison. The helper by
itself is not claimed to close a new model or general-source theorem.

Official Lean 4.35.0, exact final runs RelativeComparisonContract-001 and
RelativeComparisonIsoTransport-002. Exit0, zero warnings, two theorem
queries on propext/Classical.choice/Quot.sound only. Exact source hashes and
receipts: author-verification.json. Earlier failed endpoint-transparency
run retained and excluded. No existing mathematical file or bank edited.
No push and no global B/smoothing/DET/Poincare claim.
