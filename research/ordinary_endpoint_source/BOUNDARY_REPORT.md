# Actual boundary endpoint coordinates

`BoundaryEndpointSource.lean` constructs a genuine source partial diffeomorphism from an actual smooth lifted curve `γ : ℝ → N` whose differential is injective at zero. No desired real-axis chart is supplied. Inside any prescribed open neighborhood of `γ 0`, the chart is centered and its inverse on the real axis equals `γ` as an actual germ. In this same chart, the given immersed surface has a genuinely globally smooth compactly supported Euclidean parametrization `f₁`, with injective derivative at zero and an entire-source literal factorization. Consequently `f₁(real u) = f(γ u)` as a germ. An actual shared-boundary germ can be composed directly with this equality.

Construction: the original source chart writes the actual curve in complex coordinates locally; a smooth compact cutoff supplies a global extension of this local curve; its nonzero derivative gives the invertible derivative of the explicit two-dimensional strip. The actual inverse function theorem then constructs the chart. The final surface extension retains the chosen chart's forward and inverse maps exactly while shrinking its source.

Official Lean 4.35 fresh compilation of the frozen ordinary dependency and the new source: both exit zero with empty diagnostics. Both public theorem axiom queries use only `propext`, `Classical.choice`, and `Quot.sound`; tracked hashes unchanged. SHA256 `0eafd45826cbf629f259226d6f6c52c793f6089be3ff04ba683c2bc99ea7aebc`. Evidence: `evidence-boundary/verification.json`, freeze: `source-freeze-boundary.json`.

This supplies the actual shared-curve parametrization. The separate target tangent-plane/range bridge and the geometric exit transversality conditions are not silently inferred from curve regularity alone.
