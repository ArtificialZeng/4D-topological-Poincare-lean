# Actual compact-convex differential equivalence

The original differential `regular E E K → formal E E K` has an actual
simplicial inverse and two actual interval homotopies, for any compact convex
K in four-dimensional real inner-product E and any original p∈K. No desired
equivalence, fibration, filler, geometric compatibility or inverse is supplied
to the terminal theorem.

`CompactConvexPointRLP` starts with every original full boundary square,
uses the already proved arbitrary-K/p DS035 fibration and the actual new
compression homotopy, and strictifies with the existing relative-cylinder
lift. Zero dimension is filled by the actual point-germ extension. It then
constructs the original point-restriction inverse via boundary RLP.

`ActualCompactConvexDifferential` combines the actual regular restriction,
formal compact-convex restriction, point comparison and commuting square.
An actual translation chart, both real source isomorphisms and the exact
differential naturality square return the result to the original K for
arbitrary p. K is never redefined as a round disk.

`OneHandleDifferential` directly instantiates the literal cylindrical core
and both thin endpoint three-disks using DeepSeek DS043. All three retain
their original ambient four-dimensional germ complexes.

Official Lean4.35: all three modules compiled on their first attempt, exit0,
zero warnings, all9 owned public declarations use only the standard three
axioms. Exact receipts and source hashes are in `author-verification.json`
and `build/`. No inherited library was recompiled. Reproduction from here:

```sh
python3 compile.py CompactConvexPointRLP.lean CompactConvexPointRLP
python3 compile.py ActualCompactConvexDifferential.lean ActualCompactConvexDifferential
python3 compile.py OneHandleDifferential.lean OneHandleDifferential
```

The regular whole-attaching-trace assembly was proved in d44dfd73. Still
needed for the full index-one relative comparison: formal whole-trace
assembly and its differential compatibility, then the already existing
exact relative comparison theorem with the actual restriction maps. Higher
handles/global smoothing/DET/Casson standardness/final recognition are not
closed by this local theorem. This is an author candidate awaiting the
single assembled milestone review, not a claim of final theorem acceptance.
