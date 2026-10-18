# Actual seam chart and original sphere-tube comparison

One proof source, `CutSeamTubeComparison.lean`, with 13 public declarations. It imports only the verified canonical 473-module dependency chain: `CutSeamSpatialChart`, `CutTubeHemisphereRead` and `CocoreLateralCoordinates`. No canonical, reference, configuration or previously frozen source is modified.

The actual original time conversion is

```
s = 1/2-2*tau,
endCoordinates(tau,u,v) = ((s,u),v),
T = tau          for b=false,
T = 1-tau        for b=true.
```

All complex transverse parameters remain original: `u=Re(w)`, `v=Im(w)`, for the entire original closed normal disk, including its edge.

`longLength_eq_seamLength` identifies the actual global radial coordinate with canonical `CutTubeSeamRead.seamLength`, by their explicit rational formulas and their naturally nonzero denominator. `chartMap_eq_sphereTube` then proves the literal pointwise equality of the new three-dimensional open chart with the original sphere tube at either endpoint. Its conditions are only actual chart-source membership, `tau<1/4` and the cut-plane height bound; the desired chart/tube equality is never a premise.

The conditions are subsequently derived. `height_abs_lt_three` uses the already proved actual lateral-chart source of every original closed-disk parameter. Continuity gives a genuine real neighborhood of time zero on which the spatial chart source, `tau<1/4`, `seamA>0` and strict `abs(seamY/seamA)<3` all hold. The final endpoint theorem is

```
exists_endpoint_neighborhood negative b w :
  exists eta>0, forall tau:I, tau<eta ->
    exists hp : endCoordinates(tau,Re w,Im w) in actualChartSource,
      seamA>0 and abs(seamY/seamA)<3 and
      chartMap(...,hp)=original sphereTube(endParameter b tau,w).
```

Thus no endpoint source, positive-distance, height-margin or target-coordinate-recognition hypothesis remains in this final neighborhood result. The neighborhood may depend on the sign, port and original closed-disk parameter; no uniform time interval for the entire disk is claimed.

This batch does not prove the whole dumbbell-union local membership criterion, compact exclusion, ambient local flatness, a global collar, simultaneous marked standardness or Kirby-zero framing.

Fresh author gate:

```
python3 research/cut_seam_tube_comparison/verify.py
```

`source-freeze.json` binds the proof source. `evidence/verification.json` records complete official Lean 4.35.0 source compilation, every public axiom query, actual import-header/configuration hash stability and forbidden-token/import checks. Independent review remains separate.
