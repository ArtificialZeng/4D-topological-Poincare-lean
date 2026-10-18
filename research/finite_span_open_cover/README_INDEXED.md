# Indexed actual Span stars

`IndexedSpanStars.lean` is frozen in `source-freeze-indexed.json` (SHA `524c8f3c27e5437c4550b1a1756b281f421ed0b35740bac311b48a75c027849a`), with 26 public declarations. Author evidence `evidence_indexed/verification.json` is PASS: the two frozen base dependencies and this whole source were freshly compiled with official Lean 4.35.0, zero diagnostics, all 26 queries use only the standard three axioms, and 4104 actual import-header sources / 4142 tracked hashes stayed unchanged. Root's separate independent review is `../finite_span_open_cover_indexed_peer_review/REPORT.md` and its evidence directory. The base two-source independent review is separate at `../finite_span_open_cover_base_peer_review/`.

For arbitrary index type ι, topological families A k and B k, index-preserving continuous family `i k : C(A k,B k)`, and arbitrary `f : C(Σ k,A k,P)`, namespace `Poincare4D.SpanOpenCover.Indexed` constructs the actual mapping-cylinder homeomorphism

`cylinderSigmaHomeomorph : MappingCylinder (familyMap i) ≃ₜ Σ k, MappingCylinder (i k)`.

The map is defined by actual quotient reparametrization and the proved Sigma-adjunction homeomorphism. Its original-child, cylinder-product, and height formulas hold on every representative. The index does not come from an added geometric cover field.

`componentLowMap` is an actual open embedding of the height-<2/3 piece for component k into the whole low mapping cylinder. `starMap i f k` composes it with the actual low-region open embedding in Span. Its range `starRegion i f k` is open, the ranges are pairwise disjoint, their union is the entire `childRegion`, and together with `parentRegion` they cover every point of the actual Span quotient. The same formulas give the exact original-child and cylinder trace values.

`starHomeomorph` identifies the star with the actual component low mapping cylinder; `starEquiv` identifies it up to homotopy with B k. Consequently `pathConnected_starRegion` requires only `PathConnectedSpace (B k)`. `pathConnected_parentRegion` requires only path connectivity of P. In particular, no path connectivity of the entire disjoint union Σ B k is asserted or assumed.

The index need not be finite or nonempty. Neither i nor f needs to be injective; no compactness, separation, manifold, retraction, open-cover, or group-generation condition is assumed as a substitute for these actual constructions. The parent/star overlaps are treated in the separately frozen continuation `IndexedSpanOverlaps.lean`; no free-group basis, whole-stage nullity, limit simple connectivity, framing, or final Poincare theorem follows merely from this file.

Reproduce the author gate with `python3 research/finite_span_open_cover/verify_indexed.py`. It resolves the actual recursive import headers and hashes proof sources, package configurations, manifests, and checker provenance before and after. Its fresh `objects_indexed` precede the canonical environment; no author dependency object path is added.
