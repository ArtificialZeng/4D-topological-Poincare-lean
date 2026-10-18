# Independent audit: BoundaryPeriodicFamily

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicFamily.lean`.
SHA-256: `a463ff2b626313fea9ff740afe5171b7b902d23ebd17f76456746b3e6500b426`.

## Width comes from an actual proved strip

`outsideWidth` chooses the positive width from the previously proved
`BoundaryPeriodicOutside.exists_uniform_strip_strict`. Its positivity and
uniform actual-base membership are theorem consequences, not fields or
extra assumptions on a proposed family. `width` is the minimum of half
the actual local gap and half this outside width. It is positive and
strictly smaller than both, so the same transverse base coordinate is
valid in the local and outside constructions.

The transverse space is `Ioo(-width,width) × R`. Its second coordinate is
an unrestricted real angle parameter. `localTransverse` preserves both
actual coordinate values while restricting the first to the larger local
interval. `localFamily` is the actual jointly continuous closed local
family composed with this continuous restriction.

## Actual outside family and complete face agreement

`outsidePoint` uses the actual complex Bezier base `gamma(t,u)` and the
actual radius-r normal phase

```
pi/2 - epsilon*(1-2*smoothstep(t))*u/2 + v.
```

The chosen uniform-strip theorem supplies actual outside-base membership
for every closed time, including both endpoints. The actual normal has
norm exactly r, so its inclusion lies in the actual plumbing boundary.
`continuous_outsidePoint` proves joint continuity in time, u, and v.
No existence of local charts or injectivity is assumed to define this map.

At time 0 the normal angle is `pi/2-epsilon*u/2+v`, and at time 1 it is
`pi/2+epsilon*u/2+v`. These are exactly the canonical normal angles of the
two full local port faces. The actual base endpoint formulas use
`+1+iR exp(iu/2)` and `-1+iR exp(-iu/2)`, respectively. The checks retain
the minus sign at the second endpoint and the same real transverse v.

`outsidePoint_zero` and `outsidePoint_one` identify these actual outside
points with the two actual marked ports. `faces_zero` and `faces_one`
then use actual quotient coherence to identify both complete local and
outside faces in `BoundarySpace`. The equalities hold for every point of
the transverse space; they do not merely compare central curves.

## Actual joint circle descent

`periodicFamily` applies the independently audited proper-product circle
pasting theorem to the two actual continuous interval families. The
result is a continuous map on `loopCircle × Transverse`, jointly in all
parameters. The circle convention traverses the local family forward and
the outside family backward, with the stated full-face agreements.
`periodicFamily_interval` retains that exact concatenated interval
parameter. `periodicFamily_zero` is the actual left marked port for every
transverse point. `coreCircle` is the actual restriction at transverse
zero, not a new independently chosen loop.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight key public endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Frozen target and three actual construction dependencies have unchanged
  before/after hashes.
- No Lean source or aggregate was modified by the audit.

Evidence: `research/boundary_periodic_family_semantic/`, including the
independent query source and output, direct-source log, query list,
before/after hash snapshots, and verification metadata.

Queried endpoints: `width_pos`, `continuous_outsidePoint`,
`outsidePoint_mem_boundary`, `faces_zero`, `faces_one`, `periodicFamily`,
`periodicFamily_interval`, and `coreCircle`.

## Scope

This is an actual jointly continuous periodic family in the boundary.
Because v is unrestricted and enters circle exponentials, no global
injectivity of the family follows; at either port v and v+2pi already
give identical points. The contracts correctly do not assert a uniform
injective solid torus, periodic disk bundle, return transport, or framing.

