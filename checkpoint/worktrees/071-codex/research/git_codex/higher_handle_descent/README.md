# Original higher-handle hemisphere comparisons

The actual differential on each of the four original index-two/index-three
positive and negative attaching hemispheres has a two-sided simplicial
homotopy inverse. These are author-compiled candidates; full attaching descent
is not claimed.

The original ordinary product spaces, source/model/target types, half carriers,
and actual differential are retained. First the existing Mathlib stereographic
projection is shown to map opposite closed hemisphere/equator to radius-two
ball/sphere. Then original polar coordinates produce an ambient chart with
unchanged positive radius. An existing orthogonal linear equivalence sends its
coordinates back into the original side space. Taking the product with the
identity on the original free space gives an actual ambient self-chart of the
original handle source. The flattened half is thin, compact, and convex.

The result consumes `LashofNormedCompactConvexDifferential` from proof
`19e2e2447caf5afe78f40aaa08460ef8cd0e9317`, not a fictitious inner-product instance
on the ordinary product norm. Actual source-chart isomorphisms and the original
differential naturality square transfer both homotopies back to the original
curved half. No target or formal-model replacement is hidden.

## Terminals

- `LashofOriginalHigherHalves.two_negative_differential_homotopy_equivalence`
- `LashofOriginalHigherHalves.two_positive_differential_homotopy_equivalence`
- `LashofOriginalHigherHalves.three_negative_differential_homotopy_equivalence`
- `LashofOriginalHigherHalves.three_positive_differential_homotopy_equivalence`

## Evidence

`author-verification.json` records six final official Lean4.35 builds (five
mathematical modules and one target/API smoke), exact source hashes and all
58 public axiom queries, zero warnings. All queries use only `propext`,
`Classical.choice`, `Quot.sound`. Earlier numbered failed builds are retained
as development history, and are not accepted evidence. `Targets.lean` only
introduces literal carriers/checks interfaces; its type expressions are not
counted as proofs. Build objects are ignored by Git.

Rebuild in manifest order with:
`python3 research/git_codex/higher_handle_descent/compile.py <source> <module>`.
The compiler and exact inherited object banks are recorded in each receipt.
No full-bank recompilation is needed for this local proof chain.

## Remaining boundary

`API_AND_GAPS.md` records the bounded inspection and subsequent resolved leaves.
The actual regular restriction from a hemisphere to its equator still needs
proof, as does the correct homotopy descent to the whole original attaching
set. An existing full-dimensional core-to-attaching fibration does not state
this thin pair result. The final Freedman formalization is not complete.
