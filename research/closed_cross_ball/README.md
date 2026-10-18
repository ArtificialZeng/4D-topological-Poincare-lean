# Actual closed plumbing cross is a closed four-ball

Namespace: `Poincare4D.ClosedCrossBall`.

For every `0<r≤R`, this batch constructs

```
homeomorph (hr:0<r) (hrR:r≤R) :
  KinkyPlumbing.closedCrossSet r R ≃ₜ Metric.closedBall (0:E4) 1.
```

It uses the actual union of two closed tubes, an explicit positive homogeneous
radial function, and canonical `StandardKirbyReference.realCoordinates`.
The full boundary and inverse formulas are part of the verified contract.
Convexity of the cross is neither assumed nor used.

Sources, in dependency order:

| File | Public declarations | Frozen SHA-256 |
| --- | ---: | --- |
| `CrossGauge.lean` | 19 | `8912e7e7337edcc98af7ceb74b919fb5bcfc052e2b9b6b0961761e75268b9b05` |
| `ClosedCrossBall.lean` | 13 | `a019e5cdd81277e48c05d64c5458ae2b6c62c28d5d8693285e3b5bc74bd2c8ba` |
| `ClosedCrossBoundary.lean` | 13 | `9607aafd0de9fb615395c391db4623c1dab94945507f9fdbb818df350d4922cd` |

`source-freeze.json` records all three hashes and canonical provenance.
Reproduce the fresh-source and all-45-public gate with

```
python3 research/closed_cross_ball/verify.py
```

`evidence/verification.json` records its actual result, commands, empty
whole-source logs, axiom list and complete import-header/configuration
before/after hashes. Independent review is required before integration.

Final author gate: PASS, three complete fresh sources and all 45 public
queries; only `propext`, `Classical.choice`, and `Quot.sound`; 4,980 actual
header sources and 5,016 tracked hashes unchanged; forbidden/unresolved zero.

This proves the ball comparison for the actual compact crossing and its
signed local quotient. The separate half-outside collar absorption and
CutParent-to-cross construction are not conclusions of this batch. No
smoothness, Kirby framing, ambient isotopy or Casson-handle standardness is
asserted.
