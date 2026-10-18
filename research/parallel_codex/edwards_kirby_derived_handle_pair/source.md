# Assigned source and exact scope

Root task, 2026-10-18: produce the actual four-dimensional derived-cell handle
pair used in Edwards–Kirby, printed pp. 71–72, property (b), as geometric input
to the finite-gluing consumer. Work only in this directory. No canonical writes.

For a finite geometric simplicial complex `K` in the original real four-space,
assume `IsCombinatorialManifoldWithBoundary 4 K`, `s ∈ K.faces`,
`s ∉ (boundaryComplex 4 K).faces`, `s.card = k+1`, `k ≤ 4`. Put
`A = (derivedNeighborhoodCell K s).space` and
`B = A ∩ ⋃ t, ⋃ (_ : t.Nonempty ∧ t ⊂ s), (derivedNeighborhoodCell K t).space`.
Construct a pair homeomorphism from `D^k × D^(4-k)` to `(A,B)` with the whole
`∂D^k × D^(4-k)` mapping exactly to `B`. A stronger PL product of standard
simplices is acceptable. No desired pair map, collar, unknotting, or extension
may be an input. Ambient four-dimensional PL Schoenflies is not assumed.

Primary source read as existing page renders:
`research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p71.png`
and `ek-p72.png`. Reference Lean sources are the read-only `stable435` copies.
Property (4), the thickened embedding with an unbounded normal factor, is a
subsequent consumer and is not identical to property (b).

The original four-dimensional Poincare theorem remains unresolved.
