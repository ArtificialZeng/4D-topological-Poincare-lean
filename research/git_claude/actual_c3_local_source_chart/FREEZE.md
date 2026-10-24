# Freeze — CL-ACTUAL-C3-LOCAL-SOURCE-CHART

- `source/C3LocalChartTarget.lean`: built by `environment/build.py` into `build/C3LocalChartTarget-001.json`, exit 0, zero warnings, std3.
  The source sha256, olean and environment are recorded in that receipt.
- Byte-identical to probe run `001-TargetProbe`. Committed BEFORE any proof.
- Frozen: `Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget`, and its literal raw consumer.
- Statement: for every original `T`, `hT` and `w : Vertex T 2` there is an `OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁)`, with `t₁ = 1/4` the source of proof `5f3988c1a`, such that
  - `(1/8, 7/36)` is in the source and maps to `Sum.inr (1/8, crossingSource …)`;
  - every source point satisfies `0 < t < 1/4` and `1/8 < r < 1/4`, and `χ x = Sum.inr (t, radialSource … r)` with existential subtype proofs;
  - `fVal (truncC3Map (χ x)) = thirdCoreTrack T w t (radialSource … r)`.
- `radialSource`, `crossingSource`, `TruncatedC3Source` and `truncC3Map` are unchanged.
