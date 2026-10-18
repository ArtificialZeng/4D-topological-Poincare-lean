# CX010 — produce a cusp inside the given open ray neighborhood

For `E3 = EuclideanSpace ℝ (Fin 3)`, the only geometric inputs are a set `V : Set (ℝ × E3)`, `IsOpen V`, `(0,0) ∉ V`, and membership `(t,0) ∈ V` for every `t ≥ 3/4`. Define, rather than assume, the continuous positive width

`width c V t = min 1 (Metric.infDist (max c t,0) Vᶜ / 2)`.

The actual terminal map is `RadialCuspProducer.cusp (3/4) (1/(4*Real.exp 1)) (width (3/4) V)`. Prove full-domain open embedding, properness of its restriction to the whole literal closed halfspace, whole range contained in the original V, and exact center `(1,0)`.

The original cusp producer is reused from the immutable nonauthor `radial_cusp_producer_peer/evidence/objects` prefix (proof commit 37131dd3; root peer 3c5afb3c), not DS006. The complement is genuinely nonempty because it contains `(0,0)`; this matters for strict positivity of real-valued infDist. At an actual output height `t>c`, clamping disappears and the existing strict transverse norm bound is less than the distance to the complement. No chart, desired map, fitted width, or containment conclusion is an input. Generic helpers may use a real normed space; the terminal E3 and scale are literal.

This is a width-and-containment producer, not an original-manifold global tube or S2 theorem. All prior source/freeze/cache files remain read-only. No new reference compilation should be needed: the existing peer ledger already contains HausdorffDistance with exact source/main/native-family bindings.
