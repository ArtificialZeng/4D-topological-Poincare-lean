# Actual local interval triviality (Milnor 6.8)

## Frozen source and scope

- `IntervalLocalTriviality.lean`: SHA256 `032a8c1cd1b0ba026dba66d25b2a93671fd731c5bda7f9a7795a504f41b60090`, three public declarations.
- `IntervalTriviality.lean`: SHA256 `b3c515dd7a6ae152893ee5694b605f8e0136ba6d2d716fc4321b088bef8caec4`, three public declarations, two private proof helpers.
- The former only assumes a topological model with a zero. The final gluing theorem assumes a finite-dimensional real normed model, with no dimension-positivity hypothesis. The base and representative total space are arbitrary topological spaces.
- The old frozen pullback source and every other author's source were read only. The final proof actually consumes `HalfIntervalTriviality.isTrivial_of_closed_retraction_cover`.

## Exact output

In `PunctureSmoothing.Microbundle`, for an actual `ξ : Microbundle F (B × unitInterval) T` and `b : B`,

```lean
exists_local_interval_trivialization ξ b :
  ∃ V : TopologicalSpace.Opens B, b ∈ V ∧
    (pullback ξ (intervalNeighbourhoodInclusion V)).IsTrivial
```

Here `intervalNeighbourhoodInclusion V` is the literal map `(v,t) ↦ (v.val,t)`. The total space of the pullback has the equalizer-subtype topology from `MicrobundlePullback`. Triviality is a section- and projection-preserving actual `GermEquiv` to the product microbundle, not a global homeomorphism of representative total spaces.

The first source also produces actual finite-subdivision data: `t : ℕ → I`, `t 0 = 0`, monotonicity, eventual equality to `1`, and triviality of the literal pullback over every `V × Icc (t n) (t (n+1))`.

## Proof construction

1. At each `(b,t)`, choose an original microbundle chart and a product rectangle contained in its base. Compactness of `I` gives a finite time subcover. Intersect only the associated finitely many open base neighbourhoods.
2. Apply Mathlib's proved `exists_monotone_Icc_subset_open_cover_unitInterval` to the resulting open cover of the actual unit interval.
3. A pulled-back chart containing every section value is composed with `pullbackTrivialHomeomorph`; this explicitly constructs the trivial germ for each closed time-piece.
4. Over a prefix `V × Icc 0 t`, split into the two closed sets with time at most/at least the previous cut. The retraction is exactly `(v,u) ↦ (v,min u s)`. Genuine pullback composition equivalences transfer the previous prefix and next piece to these closed restrictions.
5. Apply the already-proved two-closed-piece theorem and induct. The initial prefix is the first actual piece, and an eventual-`1` prefix is pulled back along the whole-interval inclusion. Repeated cuts and endpoint-degenerate pieces are retained and valid.

No finite-piece trivialization, common neighbourhood, interval lift, bundle representation, or final triviality is assumed as an input. The local charts in the original microbundle definition are the only geometric source.

## Verification

Both complete source files passed official Lean 4.35.0 development compilation with zero diagnostics (`development/IntervalLocalTriviality.run.json`, `development/IntervalTriviality.run.json`).

`interval-local-evidence/verification.json` is final PASS: fresh two-source compilation (the pullback prerequisite and local-subdivision source), all 83 compiled constants including private/generated, 19 public declarations (3 new), only `propext`, `Classical.choice`, `Quot.sound`; 3057 actual headers including implicit `Init`, 28688 tracked hashes unchanged.

The final `interval-triviality-evidence/verification.json` is **PASS** (session 44648, exit 0): ten complete fresh sources, every source zero diagnostics; all 219 compiled constants checked natively including private/generated; 69 public declarations, with 3 in each of the two new sources. All transitive axioms are standard three. The actual loader matched the recursively resolved 5058 headers including implicit `Init`; all 51655 tracked source/config/cache/sidecar hashes were unchanged before and after. New ten-source objects were built in an initially empty isolated tree; same-batch author objects were excluded.

This is author integration, not an independent peer review. Existing canonical/reference/package objects are explicitly reused read only; a whole-library rebuild is not claimed.

## Remaining logical boundary

This proves local triviality over a whole compact time interval. A globally compatible interval retraction lift over a paracompact base, the corresponding homotopy theorem, and its actual puncture-tangent consumer still need their own producers and integration. This report does not assert that those remaining consumers or the original four-dimensional theorem have been proved.
