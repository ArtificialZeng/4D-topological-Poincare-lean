# Remaining whole-disk construction, after the checked cap charts

This is an attempted construction, NOT a Lean theorem, framing calculation,
or neighborhood certificate. The terminal proved consumer is
`Round6AmbientCapCharts.originalCap_local_flat`. The full retained-solid-torus
pair target is unchanged and unproved.

## What can now be reused

There is an actual clean three-dimensional product across both entire caps
and all their seam longitudes, and open S3 charts whose intersection with
the entire old disk is exactly a coordinate plane. Thus the cap interiors
and the cap/parent joins need not be reconstructed. Their complete varying
normal endpoints are `±sqrt(r*r-v*v)+i*v`, on the original radius-r circle.
The product continues to actual parent points
`±(sqrt(r*r-v*v)+eta*t)+i*v`, not to smaller-radius child caps.

## Concrete route for the remaining page

The actual `BoundaryPeriodicLocal.angleMap` supplies the right local flow.
At physical radial coordinate sigma, changing v from zero adds

```
first angle:  epsilon * weight(sigma) * v
second angle: (1-weight(sigma)) * v.
```
Its first radial coordinate is independent of v. This is exactly the
v-dependence of the literal `localCoordinates`; it is not a guessed rigid
rotation. At sigma=gap the weight is zero; at sigma=-gap it is one. On the
outside ribbon, `normalAngle(t,u,v)=normalAngle(t,u,0)+v` with unchanged
base. Hence a whole-page transverse family should use the corresponding
weighted Hopf phase on the local part and `surfacePhase(z)*exp(v)` outside.
Full closed-port compatibility still needs to be proved for this family,
including both signed swaps and points outside the small generator ribbon.

For the fixed radius-r filling, v-translation cuts a leaf at real endpoints
`±a(v)` with `a(v)=sqrt(r*r-v*v)`. First deform the real ribbon coordinate
from the old cut ±r to ±a(v), then perform the actual phase change. To match
the checked cap collar literally, this deformation should be
`u -> ±(a(v)+(|u|-r))` close to ±r, with a supported interpolation farther
out. Alternatively reparameterize the checked collar coherently. The
support must lie below BOTH the protected tube radius and the old page's
strip radius; these margins are positive for the actual finite small r.
The old real-slice intersection theorem can establish preservation of the
old page during the radial part. This preservation and joint continuity
have not been proved here.

**Do not infer a continuous family from the chosen old
`GeneratorRadiusChange.parentHomeomorph`.** That definition chooses an
existence witness separately at each radius. The exported witness equations
control its chart and whole outer mark, but do not themselves prove joint
continuity in the target radius or pointwise identity on every other page
point. A canonical supported formula or a separate parametric extension
proof is required.

## The outer boundary needs an actual moving strip

Pure phase rotation fixes the zero-normal outer center at every v, so it
cannot be the whole-disk product. On the old outer annulus a plausible
formula is

```
(z,t,v) -> outerMark (z,
  normalRadius * surfacePhase(outerBase z) * (t*cos(v)+i*sin(v))).
```

At v=0 this is exactly the old complete annulus; at t=1 it matches the
outside phase leaf. At t=0 it moves the actual center transversely. This
strip formula, including its whole closed normal-disk edge, is not yet a
proved component of the global product.

One possible coherent ambient extension on each outer normal disk is a
latitude homeomorphism sending the real diameter to that horizontal chord,
interpolated over a base collar to the normal rotation used near the inner
ports. Such an extension must be constructed, and its inverse and gluing
proved. It must not be replaced by an assumed extension or a phase-only
normalization.

## Exact next obligations

1. Construct the remaining actual local/outside/outer transverse maps with
   full closed-port and collar compatibility and a fixed old mid-slice.
2. Match their moving cut ends to the checked cap product and prove all
   cross fibers/joint continuity. This must give a genuine whole-disk
   product, or an ambient flat atlas covering every remaining disk point,
   including half-plane charts along its original outer boundary.
3. Obtain a coherent normal neighborhood and compare it with the WHOLE
   retained closed attaching solid torus. No normal-disk edge points may
   be discarded. Then construct an ambient S3 homeomorphism and extend
   over the ball.

No true full-pair invariant obstruction has been found. No zero framing,
whole-pair homeomorphism, pointwise marking extension, arbitrary Casson
standardness, or Poincare theorem is asserted.
