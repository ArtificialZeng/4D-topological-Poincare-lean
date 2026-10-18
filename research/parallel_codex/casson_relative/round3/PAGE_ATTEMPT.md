# Attempted compression page; not a proof of the pair

The immediate consumer is the full setwise attaching-solid-torus pair on
`FiniteSingleCancellation.Filled sign`. The construction selected before the
new Lean source was written is recorded in `CONSTRUCTION.md`. This file gives
the attempted missing global step and why it has not been supplied. None of
the existence statements described as needed below is a theorem of this run.

Write `epsilon = BoundaryPeriodicLocal.epsilon (sign 0)` and
`c = BoundaryPeriodicLocal.phaseConstant (sign 0)`. In the actual local
crossing coordinates, the proposed page has angular equation

```text
beta + epsilon * alpha = c  (mod 2*pi).
```

The existing `angleMap` formula makes the left side `c+v` on the local
periodic tube. Thus the intended page strip is the entire real diameter
`(u,v)=(u,0)`, not just its core. At the two full port faces the existing
`physical_left` and `physical_right` equations must be used. Those equations
are available in `BoundaryPeriodicLocal.lean`; no new port identification is
allowed. The rest of the page would have to be constructed in the actual
outside pair of pants.

## Proposed outside phase extension

For the actual outside base `P`, a unit normal graph would give an embedded
surface there. A proposed background phase is

```text
b(z) = exp(i*c) * phase((z-1)*(z+1))^(-epsilon),
f(z) = b(z) * exp(i*h(z)).
```

The exponent notation here denotes the integer sign +1 or -1, not a chosen
branch of a complex power. The real correction `h` would have to be extended
from the union of BOTH complete inner circles, an embedded closed outside
generator strip, and the outer circle. The intended prescriptions are:

```text
z near +1, |z-1|=1/4:   h(z) = epsilon * arg(z+1)
z near -1, |z+1|=1/4:   h(z) = epsilon * (pi + arg(1-z))
z=gamma(t,u):           h(z) = normalAngle(sign 0,t,u,0) - c
                             + epsilon*(arg(z-1)+arg(z+1))
|z|=3:                 h(z) = -c + epsilon*arg(1-1/z^2).
```

On the strip, the arguments of `z-1` and `z+1` would use continuous branches
in the upper half plane. Near the negative inner circle, `pi+arg(1-z)` is
essential: using the principal argument of `z-1` around that entire circle
would introduce an artificial discontinuity. The outer prescription is
intended to give `f(z)=phase(z)^(-2*epsilon)`, compatible with the one-kink
correction twist. This compatibility calculation is a proposed surface
construction, not a calculation of the actual pair's framing invariant.

The intended next use of a real-valued extension theorem is legitimate only
after the strip prescription defines a single continuous function of `z`,
and the prescriptions agree on all intersections with the full inner
circles. The existing three-dimensional tube embedding does not supply
injectivity of its two-dimensional base projection. That implication was not
used. `BoundaryPeriodicOutsideInverse` supplies actual planar inverse charts
along the core, and `BoundaryPeriodicOutside.injective_core` supplies the
core arc's injectivity. Together with `CompactCoreTube` these can produce a
sufficiently narrow embedded base strip, but they do not state that the
FULL already chosen finite tube radius lies in that strip.

No graph `f` on all of `P` was produced here. No Tietze-extension output was
substituted for the missing well-defined closed-set input.

## Concrete width-normalization option, not implemented

There is a possible way to avoid imposing an extra condition on the actual
chosen radius. Let `r` be that radius, choose `0<d<r<R` with the closed
radius-`R` tube inside the existing protected tube, and consider this precise
radial change of the normal plane:

```text
rho(s) = d*s/r                         for 0 <= s <= r
       = d + (R-d)*(s-r)/(R-r)         for r <= s <= R
       = s                             for R <= s.
phi(0)=0;   phi(w)=rho(|w|)*w/|w|      for w != 0.
```

Its inverse uses the piecewise-linear inverse of `rho`, interchanging `r`
and `d`. In the actual open tube the intended map is
`(theta,w) -> (theta,phi(w))`, extended by the identity outside its image.
The old `ExplicitPeriodicTube.ambientTube` is an actual open embedding and
retains the entire transverse disk. The old protected tube is disjoint from
the retained collar. These are the appropriate inputs for constructing this
ambient change; a closed disk alone would not justify extension by identity.

This is a positive support construction, not a restriction on the unknown
unknotting map. Its required remaining work includes the full global map and
inverse, identity near the support boundary, all actual tube equations and
fixing the entire outer torus. To use it on the FILLED sphere one must also
prove the actual surgery-exterior/replacement decomposition and descend this
map with the matching scaling of the attached child's free face. Neither
that descent nor a substitution of a different filled-parent model occurred
in this run. Caps at normal parameters `+d,-d` INSIDE the original radius-`r`
child would not lie on its free boundary and were specifically not used.

## Geometric kernel still missing

Even after completing either full-width strip injectivity or the supported
width normalization, the proposed graph has to be glued to the actual local
page and an outer radial annulus and proved to be an embedded, two-sided
once-punctured torus. It must meet the actual attaching tube in exactly its
whole real-diameter annulus, with no additional intersections. Removing that
annulus and attaching the checked two boundary caps must then give an actual
locally flat disk in the filled sphere. Finally, a normal neighborhood and
ambient sphere homeomorphism must carry the ENTIRE original outer solid
torus, including its normal-disk boundary, onto a standard one.

The checked replacement and cap maps provide the actual attached-side faces
and their full gluing equations. They do not provide this global parent page,
the compressed disk, the torus neighborhood, or the sphere map/inverse. No
invariant obstruction, incorrect framing diagnosis, or corrective tube has
been established. The pointwise corrected marking remains a subsequent
question after the setwise pair.
