# Exact relative handle comparison: first actual trace obligation

Owner: Codex child actual_boundary_rlp. Scope: this new directory only.
Sources: Lashof Aarhus notes pp.292–296 (uniform spatial germs and restriction),
pp.305–306 (relative comparison); the original model one-handle attaching set
is `LashofHandleContract.attaching = {x | |x 0|=1 ∧ ‖transverse x‖≤1}`.

## Final consumer, not yet claimed

For the original handle pair X ⊆ K, the actual restriction maps p (regular)
and q (formal), actual differentials dK,dX, an original arbitrary parameter
simplicial set P, original `fX : P ⟶ regular X`, original
`φK : P ⟶ formal K`, and chosen actual `H : Homotopy (fX ≫ dX) (φK ≫ q)`,
produce `fK` with `fK ≫ p = fX` and actual `H' : Homotopy (fK ≫ dK) φK`
whose whole map satisfies `H'.h ≫ q = H.h`.

`GeneralComparison.exists_comparison_of_homotopy_equivalences` already proves
the abstract step. The actual four regular restriction fibrations already
exist. Repeating either is not new progress. The remaining application needs
actual horizontal comparisons on the whole original core and attaching trace.
The new absolute unit-disk comparison alone does not establish those for a
sphere-times-disk trace or by merely calling a rectangular core a round disk.
No desired comparison is inserted as a new hypothesis here.

## First precise actual trace producer

For disjoint closed X,Y in a normal original M, arbitrary parameter P and
original `f : Germ P M Q X`, `g : Germ P M Q Y`, prove:

```lean
∃! G : Germ P M Q (X ∪ Y),
  restrict Set.subset_union_left G = f ∧
  restrict Set.subset_union_right G = g
```

This must construct actual representatives on one common open union, with
total local-homeomorphism regularity. It assumes no pasted representative,
no compatibility certificate, no replacement carrier. Uniqueness uses the
original uniform germ equality, not parameterwise equality.

Then assemble TWO prescribed component homotopies into the actual whole
union homotopy, retaining the original whole-union endpoints and both
component homotopies literally for every time and parameter. Specialize to
the actual one-handle endpoints x₀=-1 and x₀=1, prove their closedness,
disjointness, and union = the original entire attaching trace.

This is the missing spatial trace-assembly obligation, not a claim that full
relative comparison or global smoothing is already complete. Whole core and
component disk transport and formal trace comparison remain to be supplied.

## Implementation boundary and attribution

`SeparatedTraceGerms.lean` constructs the actual unique union germ and preserves
both original geometric homotopies. `SeparatedTraceSSet.lean` derives all
parameter reindexing equations from uniqueness, and thus proves the actual
union universal property for **arbitrary** simplicial parameters. Its
`exists_cover_homotopy` keeps both whole homotopy maps literally equal to the
original component maps. It does not presume an infinite common neighborhood.

`OneHandleTraceAssembly.lean` is the literal original-attaching-set consumer.
The geometric six-lemma package `OneHandleTraces` is a separate DeepSeek DS042
assignment, not duplicated here. Codex owns the uniform germ and simplicial
assembly; DeepSeek owns the actual endpoint sets' closedness, disjointness,
union with the original attaching set, and nonempty witnesses. Acceptance of
the specialized file requires a successful build against that actual package.

The continuation is the true differential comparison on each original
component and on the whole original core, then the existing exact relative
comparison theorem. The compact-convex regular compression extension is a
possible next producer. No such result, full higher-index attaching-trace
comparison, global smoothing, Casson standardness, DET or recognition is
claimed by this scope.
