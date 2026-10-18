# Independent semantic audit of the actual kink crossing chart

Audited source: `formal435/Poincare4D/KinkNormalCrossingChart.lean`, namespace
`Poincare4D.KinkNormalCrossingChart`. The audit does not modify that source
or introduce new geometry. Final source hash and independent kernel-check
metadata are recorded in `kink_normal_chart_audit/verification.json`.

Frozen SHA256:
`f23446fd74f9cf73dccb500d84b288c08f63937c7373c4bbd0f0132266b8d179`.
The independent direct-source command
`lake env lean Poincare4D/KinkNormalCrossingChart.lean` returned exit 0
with an empty diagnostic log, hence zero warnings. A separate audit of
14 key declarations covering positivity, both inverses, both smoothness
proofs, the assembled partial diffeomorphism, full cap ranges, actual
axis identities, cap coverage and complete core-image equality returned
exit 0. The only dependencies reported were `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurred. Raw logs
and the exact audit source are in `kink_normal_chart_audit/`.

## Mathematical conclusion

The module constructs an actual smooth ambient partial diffeomorphism for
the two branches of the polynomial sphere core. No substantive error was
found in the domain conditions, square-root choice, inverse formulas, or
axis identities. This is a geometric coordinate statement about the actual
core, beyond a statement about its tangent planes.

Put `q(a)=a₀²+a₁²` and `h(a)=sqrt(1−q(a))`. For a nonzero real parameter
`s`, the map and its inverse are

```text
Ψ(u,v) = (u+v, h(u+v)(u₀−v₀), s h(u+v)(u₁−v₁)),
u = 1/2 (y₀+y₂/h(a), y₁+y₃/(s h(a))),
v = 1/2 (y₀−y₂/h(a), y₁−y₃/(s h(a))),
a = (y₀,y₁).
```

The exact source is the open set `q(u+v)<1`. It places no separate bound
on `u` or `v`. The exact target is the open cylinder `q(y₀,y₁)<1`, with
unrestricted last two coordinates. These are legitimate matching open
sets: the inverse always has `u+v=a`, while the map always has first two
coordinates `u+v`. In particular this is not an unproved restriction to
an arbitrarily selected small product neighborhood.

`height_pos` proves strict positivity on the actual open disk. Hence
both denominators `h(a)` and `s h(a)` are nonzero. The endpoints `q=1`
are deliberately excluded; neither invertibility nor smoothness across
that boundary is asserted. `height_sq` uses the nonnegative radicand,
and the sphere-membership proofs additionally use nonnegativity of the
norm to recover norm one from its square.

Both inverse identities are proved by actual coordinate calculations.
`height_contDiffOn`, `crossingMap_contDiffOn`, and
`crossingInverse_contDiffOn` prove smoothness to order infinity on the
specified domains. In particular smoothness of the inverse is proved
from the explicit nonvanishing denominators; it is not a supplied field
or an inference from mere continuous invertibility. `crossingChart`
assembles these proofs into the actual upstream `PartialDiffeomorph`.

## Relation to the actual sphere core

The imported core is the actual map
`core s (x,y,z)=(x,y,xz,s yz)` on the unit two-sphere in Euclidean
three-space. The vectors

```text
northVector a = (a₀,a₁,+h(a)),
southVector a = (a₀,a₁,−h(a))
```

are proved to lie on that sphere for every `q(a)<1`.
`crossingMap_north_axis` and `crossingMap_south_axis` identify the two
coordinate axes **pointwise with these actual nonlinear sphere-core
branches**:

```text
Ψ(a,0) = core s (northSphere a),
Ψ(0,a) = core s (southSphere a).
```

Thus the square-root geometry is retained. Replacing these statements by
the tangent frames would lose the content proved here. The source also
proves the full converse contracts. `range_northSphere` and
`range_southSphere` identify the two parameterization ranges with the
entire positive and negative open hemispheres. Their proofs use the
actual sphere norm equation and positivity of the selected square root.
`sphere_cap_coverage` excludes the equator from the strict base disk and
shows that every sphere point over it lies on one of the two caps.
Finally `core_image_in_target` proves the full set equality

```text
range(core s) ∩ target
  = Ψ '' ((planeDomain × {0}) ∪ ({0} × planeDomain)).
```

Therefore there are no additional global sphere-core branches inside
this chart's target. The set equality itself is valid for every `s`;
the ambient chart and inverse retain the necessary hypothesis `s≠0`.

The parameter `s` appears in the actual map and its inverse, so it is not
a decorative sign field. This module does not identify it with the
separate `negative : Bool` convention in `KinkyPlumbing`, nor prove an
oriented determinant or framed-pair comparison for that identification.

## Scope boundaries

The theorem supplies actual ambient smooth normal-crossing coordinates
for the polynomial sphere core. It does not construct a global regular
neighborhood, identify the separate compact global self-plumbing
quotient with such a neighborhood, compare the retained outer marking,
establish the `S¹ × D³` normal form or zero framing, or prove a Casson
tower theorem. Its explicit source/target and inverse avoid assuming
any of those missing results. The independent kernel and axiom results
are in `kink_normal_chart_audit/`.
