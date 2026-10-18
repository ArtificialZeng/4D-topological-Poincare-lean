# CX010 actual cusp in the given open ray neighborhood — AUTHOR VERIFIED

`CuspInOpenRay.G_properties` proves the requested four simultaneous outputs for the same explicit map

```text
width c V t = min 1 (Metric.infDist (max c t, 0) Vᶜ / 2)
G V = RadialCuspProducer.cusp (3/4) (1/(4*Real.exp 1)) (width (3/4) V).
```

The exact terminal inputs are only `IsOpen V`, `(0,0) ∉ V`, and `∀ t ≥ 3/4, (t,0) ∈ V`, with `V : Set (ℝ × EuclideanSpace ℝ (Fin 3))`. The outputs are full-domain open embedding, properness on the entire literal closed halfspace `{x // 0 ≤ x.1}`, containment of the whole range in the original V, and the exact center value `G V (1,0) = (1,0)`. There is no supplied width, chart, G, range containment or lower bound on the width.

## Actual geometric argument

The excluded origin makes `Vᶜ` nonempty. For every real t, `(max c t,0)` is a point of V by the original ray assumption. Since the complement is closed, its real infimum distance from this point is strictly positive. Continuity follows from the native continuous distance-to-set map and continuous max/min operations. Thus the displayed width is positive on all of ℝ, including parameters below c.

At any actual cusp output y the accepted producer proves `c < y.1` and `‖y.2‖ < width c V y.1`. The max therefore disappears. Product distance from `(y.1,0)` to y is exactly `‖y.2‖`, which is less than half the distance to `Vᶜ` and hence less than that distance. The native `Metric.notMem_of_dist_lt_infDist` lemma gives y ∈ V. The existing genuine cusp producer supplies openness/injectivity and whole-halfspace properness for this constructed continuous positive width. The fixed scale gives `3/4 + exp(1)/(4*exp(1)) = 1` exactly.

`positive_halfspace_calibration` instantiates all conclusions at the actual nonempty open set `{x | 0 < x.1}`. The generic continuous-width/positivity and containment helpers retain their stated general normed-space inputs; only the actual terminal is E3.

## Actual official gate

- Official Lean 4.35.0, one new whole source, 91 lines, source SHA in `SOURCE_FREEZE.json`.
- Empty target slot; complete fresh compilation exit 0, **zero diagnostics**.
- Every stored native declaration of the target audited, including all generated/private entries: **12 total = 8 public + 4 generated internal, 0 private**.
- All transitive axioms are among `propext`, `Classical.choice`, `Quot.sound`; no own axiom, unsafe, partial or implemented_by declaration.
- Exact original literal consumer type checked in the native reader, plus the source's nonempty halfspace calibration.
- Actual loader: **4,853 modules = 1 fresh + 4,852 reused**; **33,992** controlled hashes unchanged before/after.
- No new reference build. `HausdorffDistance` already has an exact source/main/native-family pair in the frozen accepted cusp peer. Families include `.ir.sig` when present. Formal LEAN_PATH contains only the new output slot and the nonauthor `radial_cusp_producer_peer/evidence/objects`.
- No DS006/development/author-target fallback and no old cache mutation. The inherited reference acceptance boundary is reused, not broadened into a new proof of all old modules.

Two development compile failures are preserved: a max-rewrite definitional-form issue with unused-section warnings, followed by a remaining numerical center goal `3+1=4`. Their exact prior sources/logs remain in `development/attempt-01` and `attempt-02`. The final mathematical assumptions were unchanged; explicit `omit` and the final arithmetic close produced the zero-diagnostic development/formal source.

## Attribution and limits

This module supplies the new actual width/containment argument. It reuses the independently checked `RadialCuspProducer` body (source SHA `0518de07f4d814a6a92e9c9c4152a856a7cb755fdb2db32f578762a824b027b5`, proof commit 37131dd3, root peer 3c5afb3c), and the original Mathlib distance, continuity and topology APIs. No reference authorship is claimed.

This author gate is not independent review, root acceptance, Claude reciprocal acceptance, an original-manifold whole tube, or S2/Poincaré. The next authorized step is corridor_peer's separate empty-prefix source review and kernel gate. All old sources, freezes, caches and Git remain unchanged.
