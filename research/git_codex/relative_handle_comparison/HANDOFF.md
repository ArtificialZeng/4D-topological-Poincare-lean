# CX-RELATIVE-HANDLE-COMPARISON — actual whole attaching-trace producer

Proof commit: `d44dfd73f68cd8a6c5b1ce0d8443d809297f34bf`.
Status: AUTHOR_COMPILED; this is not a claim of full relative comparison.
Owner: Codex actual_boundary_rlp. Scope: this directory only.

## Exact results

`LashofOneHandleTraceAssembly.exists_unique_original_attaching_map` constructs
the unique map from an arbitrary original simplicial parameter K to regular
germs on the literal `LashofHandleContract.attaching`, restricting exactly to
the two originally prescribed maps on its negative/positive endpoint disks.

`LashofOneHandleTraceAssembly.exists_original_attaching_homotopy` starts with
the original F0,F1 on that complete attaching set and both prescribed component
homotopies HN,HP. It constructs H with the same original endpoints and
`H.h ≫ negativeRestriction = HN.h` and
`H.h ≫ positiveRestriction = HP.h`. Thus every parameter and every time of
the original chosen attaching data is retained, not just homotopy classes.

The underlying theorem genuinely constructs actual uniform representatives
on disjoint open neighborhoods and then their union. Its uniqueness yields
all simplicial naturality equations, without an infinite-common-neighborhood
assumption or supplied gluing/compatibility certificate.

## Joint attribution and dependencies

DeepSeek independently proved the literal endpoint-disk geometry in DS042,
commit `13c1b8af63b27316bf763b3ad9dcb4b19fcbbf16`. Those exact existing author
objects were consumed read-only, without recompiling or changing his scope.
Codex proved the uniform-germ and simplicial assembly and the actual consumer.
No duplicate progress credit is assigned to the geometry.

Earlier open-family gluing: `df97c78ed9fac952a89d4310383cb7d9000c357d`.
Other source commit bindings are in `author-verification.json`.

## Actual verification

Official Lean 4.35.0; only these three new modules compiled:

- `SeparatedTraceGerms`, final build002: exit0, zero warnings, all3 std3.
- `SeparatedTraceSSet`, final build003: exit0, zero warnings, all8 std3.
- `OneHandleTraceAssembly`, first build001: exit0, zero warnings, all4 std3.

Final exact sources match their stored receipt hashes. Logs and snapshots
preserve failed earlier attempts separately; no failed attempt is accepted.
No full-library rebuild, public push, reset or other-scope edit occurred.

## Actual remaining obligation and next producer

Full relative handle comparison still requires actual differential homotopy
equivalences on the whole original core and attaching trace. The preexisting
abstract `GeneralComparison.exists_comparison_of_homotopy_equivalences` and
original regular restriction fibrations should be reused, not rewritten.

The next exact producer is generalizing the actual point-neighborhood-fixed
radial compression from a round disk to an original compact convex carrier
containing its center. This includes the true cylindrical core and thin
endpoint disks without identifying them with round four-balls. DeepSeek DS043
is separately scoped for their compactness/convexity/center witnesses; Codex
will handle the actual regular-family compression and original-germ equations.
Higher-index whole trace comparisons, global smoothing, DET, Casson standardness
and final recognition remain unproved by this scope.
