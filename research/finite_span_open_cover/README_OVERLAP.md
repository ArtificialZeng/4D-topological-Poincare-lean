# Exact actual parent/leaf overlaps

`IndexedSpanOverlaps.lean` is frozen in `source-freeze-overlap.json`, SHA `058207016be2599d0cb0c8ca23e0e65d39b210cf343a33393088154e085743ea`, with 12 public declarations. Author gate `evidence_overlap/verification.json` is PASS: four complete dependency sources and this complete source compiled afresh with official Lean 4.35.0 and empty diagnostics, all 12 declarations use only the standard three axioms, and 4106 actual import-header sources / 4148 tracked hashes were unchanged. No forbidden token or unresolved import was found. Independent root review is separate and pending when this record was written.

Namespace `Poincare4D.SpanOpenCover.Indexed` uses the actual index-preserving continuous family `i k : C(A k,B k)` and arbitrary parent leg `f : C(Σ k,A k,P)`. The source imports the frozen indexed-star file and root's separately frozen `SpanMiddleCoordinates.lean` (24 declarations, author gate independently recorded in its own research directory).

`overlapMap i f k` is the concrete cylinder-product map `(a,t) ↦ cell(mappingCylinderProduct((k,a),t))`, for t in the true open interval 1/3<t<2/3. Its open embedding is the composition of the proved component-star open embedding and the actual middle-to-low open embedding. The exact range theorem is

`range_overlapMap : range(overlapMap i f k) = parentRegion (familyMap i) f ∩ starRegion i f k`.

The forward inclusion follows from the actual height computation and the component star representative. For the reverse inclusion, a point of the actual star is represented in its component low mapping cylinder. Taking an actual quotient representative, the original-child case has height zero and contradicts height>1/3; the cylinder case yields exactly the required middle parameter. No converse or lifting statement is supplied as an input.

`overlapHomeomorph` is a genuine homeomorphism from `A k × MiddleTime` onto the whole intersection subspace. Its pointwise formula retains the actual trace parameter. `pathConnected_overlap i f k` therefore requires only `PathConnectedSpace (A k)`, using the proved path connectivity of `MiddleTime`. The index type may be empty or infinite, and no injectivity of i or f, compactness, separation, manifold, desired cover, or group-generation hypothesis is assumed.

Reproduce with `python3 research/finite_span_open_cover/verify_overlap.py`. The gate compiles the frozen base two sources, IndexedSpanStars, and SpanMiddleCoordinates into its own fresh `objects_overlap` before compiling this source. Only those fresh objects followed by the stable canonical Lake environment are used. Exact recursive source headers, configuration and checker provenance are hashed before and after. Earlier proof sources and delivered ZIPs remain unchanged.

This batch supplies actual geometry for a later finite-star van Kampen consumer. It does not itself assert whole-stage nullity, simple connectivity of a limit, any preferred framing, Casson-handle standardness, or the final Poincare statement.
