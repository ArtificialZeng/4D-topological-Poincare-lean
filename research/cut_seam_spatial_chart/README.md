# Actual full-parameter three-dimensional seam chart

One proof source, `CutSeamSpatialChart.lean`, with 29 public declarations. It imports only canonical modules from the verified 469-module baseline, and changes no canonical, reference, configuration or previously frozen source.

The source model is `Spatial = (Real × Real) × Real`, with original parameters `((s,u),v)`. Fix either plumbing sign `negative`, either port `b`, and arbitrary real center parameters `u0,v0`. Put

```
c_b = if b then 1 else -1,
epsilon = BoundaryPeriodicLocal.epsilon negative,
shift(s,u) = c_b * epsilon * (1-2*smoothstep(s))*u/2.
```

The global phase shear is `((s,u),v) -> ((s,u),v+shift(s,u)-v0)`, with its explicit global inverse. The source is the preimage under this homeomorphism of

```
(localChart(u0).source intersect gamma^(-1)(radialSource)) × (-pi,pi).
```

It is genuinely open, and contains `((1/2,u0),v0)` for every pair of real parameters. The latter uses the actual identity `gamma(1/2,u)=I*height(u)`, whose distance from 1 is at least 1, so it belongs to the radial source.

The proved coordinate map is, literally,

```
(slope(gamma(s,u)),
 (r / longLength(slope(gamma(s,u)), norm(1-gamma(s,u)))))
   • exp(i*(pi/2+shift(s,u)+v))).
```

`isOpenEmbedding_coordinates` is obtained by composing the actual planar inverse-function open embedding, the global radial homeomorphism, the phase shear, product reassociation and the actual open reciprocal-radius/phase window. It uses no local injectivity assumption and no three-dimensional derivative assumption.

`chartMap` composes these coordinates with the existing signed `CocoreSphereChart.chart negative b` into the same actual S3. `isOpenEmbedding_chartMap` proves this is a genuine three-dimensional open chart. `chartMap_formula` retains the entire normal radius and phase.

At the middle face, the long length is exactly 1 and the phase shift is 0. For every original parameter in the entire closed normal disk, including its boundary, `chartMap_center_tubeCutDisk` identifies the image with the same actual `sphereCocore negative b (tubeCutDisk negative w)`, not a new chosen endpoint disk.

The construction does not assume or prove equality with the complete original cut-tube germ away from the endpoint. That geometric reading is a separate batch. Whole-union neighborhood membership, local flatness, simultaneous marked standardness and Kirby-zero framing are not conclusions.

Fresh author gate:

```
python3 research/cut_seam_spatial_chart/verify.py
```

The source is locked by `source-freeze.json`. Whole-source official Lean 4.35.0 compilation, all 29 public axiom queries, actual dependency/configuration hashes and forbidden-token/import checks are recorded in `evidence/verification.json`. Independent review is separate.
