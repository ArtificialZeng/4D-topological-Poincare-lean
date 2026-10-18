# Half-disk parameter derivative — author result

The complete `HalfDiskParameterDerivative.lean` source passes official Lean 4.35.0 with no diagnostics. Its one public theorem is

```lean
Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter.injective_fderiv_phi
  {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
  (hne : z ∉ corners) : Function.Injective (fderiv ℝ phi z)
```

This covers the entire closed disk except the two actual corners `{-1,1}`, including its remaining boundary points. It concerns the literal parameter map defined by `HalfDiskParameterMap`; it does not assume a derivative or immersion property as input.

The proof uses the local formula `vertical z = (z.re, (z.im + sqrt (1-z.re²))/2)`. The explicit map `(w.re, 2*w.im - sqrt (1-w.re²))` is a global left inverse of `vertical`. At the relevant points `height > 0`, both maps are smooth, so the chain rule gives a left inverse of the derivative. Actual neighborhood equality between `phi` and `vertical` then transfers injectivity.

Frozen own source SHA256: `5cfe4fe8d95f4719dc11bca4c240d3a1a7b145c7975ce77739d85e751133e948`.

Fresh prerequisite `HalfDiskParameterMap.lean` SHA256: `67bdee89b20119fc9cbee0b97c855b89cd09b75f39309fd58c53495707d3a0ff`.

The author gate freshly compiled that prerequisite and the complete new source into `parameter-derivative-evidence/objects`, then queried the sole public theorem. Both source logs are empty; its only transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. Six explicitly recorded source/config/checker/query hashes are unchanged. Normal Mathlib caches were reused; this is not a full import-closure rebuild or an independent review.

Evidence: `parameter-derivative-evidence/verification.json`. Exact source freeze: `HalfDiskParameterDerivative-freeze.json`. Reproduction: `python3 research/whitney_boundary_consumer/verify_parameter_derivative.py` from the project root.
