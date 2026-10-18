# Complete H4 atlas for arbitrary finite kink count

These four sources construct an actual complete H4 atlas on
`FiniteKinkPlumbing.Space sign`, for every `n : ℕ` and `sign : Fin n → Bool`.
There are no atlas, local-neighborhood or coverage fields. The zero-kink
case is covered by the same theorem and the same actual quotient topology.

All dependencies on the finite ports use the frozen canonical238 modules;
the same raw/canonical module namespaces are not mixed.

`FiniteKinkAnnuli` constructs the actual common annuli R ≤ ‖z‖ < R + 1/32,
times the entire closed normal disk. The actual index-gap separation bound
proves disjointness of all `2*n` translated annuli in the new outside piece.
They also map openly into the disjoint family of old one-kink outside
pieces, preserving every actual attaching parameter.

`FiniteKinkLocalAtlas` uses the already proved generic `SigmaAdjunction`
and `AdjunctionReindex` homeomorphisms to identify the old comparison model
with the disjoint family of old blocks. The common annular adjunction has
proved actual open embeddings into both that model and the new quotient.
This covers every actual local-piece point, including all seams and their
normal-disk edges. For n=0 that local branch is empty; it is not postulated
to cover the outside branch.

`FiniteKinkOutsideAtlas` covers offtrace outside points in two ways. A
strictly interior base point lies in an actual free window, which translates
to the old outside about zero while leaving the full normal coordinate
unchanged. Near the outer circle, let R_out = 4*(n+1). The actual linear
homeomorphism `z ↦ (3/R_out) • z` sends

```
R_out - 1 < ‖z‖ ≤ R_out
```

to `3 - 3/R_out < ‖z_old‖ ≤ 3`. Its inverse is constructed explicitly.
Since R_out ≥ 4, the old base norm is strictly greater than 9/4, so it
misses every old hole. The exact open-image equation is proved in the
relative old outside topology. All actual new holes were already proved
strictly inside R_out - 1. Normal-disk boundary points and outer corners
remain in these actual four-dimensional comparisons.

`FiniteKinkAtlas` exhausts actual quotient representatives. It exports
`exists_chart`, `chartedSpace`, `secondCountableSpace` and
`isManifold_zero` in namespace `Poincare4D.FiniteKinkAtlas`.

The four sources are frozen. `verify.py` checks all full sources with
official Lean 4.35.0, all 74 public axiom queries, and hashes the actual
transitive source closure before and after. See `evidence/verification.json`.

This batch proves the H4 atlas and topological manifold structure. Physical
boundary identification is a separate consumer; no global core,
fundamental-group calculation, preferred framing or standardness is
asserted here. No previously frozen proof source was edited.
