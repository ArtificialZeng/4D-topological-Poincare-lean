# The actual map and the remaining simultaneous placement

For a real displacement |a|<=1/3 and q on the unit complex circle, define

    ray_a(q) = (q-a)/|q-a|,
    rho_a(q) = sqrt(1-a^2+a^2 Re(q)^2) - a Re(q),
    angular_a(q) = a + rho_a(q) q.

`ClaspRayCircle` proves rho>0, its quadratic identity, both inverse identities,
and joint continuity. Thus angular is an actual circle homeomorphism, with
ray as inverse. The proof uses no comparison witness or linking assertion.

Put d(r)=min(1/3,max(0,(4/9)(r-1/4))). In each complex plane, at z!=0,

    P_side(z)=|z| angular_{eps_side d(|z|)}(z/|z|),
    eps_false=1, eps_true=-1,

and P_side(0)=0. Its inverse uses ray at the SAME radius. Norm preservation
makes the inverse identities exact. Continuity at zero follows from the
norm identity. Each map fixes the entire closed disk |z|<=1/4. Their product
H(z,w)=(P_false(z),P_true(w)) is one actual ambient homeomorphism, independent
of b. It preserves both coordinate norms and therefore the actual extended
cross and its gauge. It fixes the complete original local plumbing region.

Let C be the original explicit ClosedCrossBall.homeomorph (short radius1/8,
long radius1). The constructed ball map is C H C^{-1}, and boundaryMap is its
restriction to the SAME physical S3. It is essential to use this gauge
conjugation: direct application of H to Euclidean-normalized coordinates
would evaluate d at the wrong radius. Both actual inverse identities and
boundary preservation are compiled.

At radius1, a=+/-1/3. The original displaced-port direction is literally
ray_a(q), since its vector is 3q-center(side). Therefore H carries the whole
original sourceCrossBand to

    false: (q,(25/2)v),
    true:  signedSwap b (q,(25/2)v).

All v in the closed radius1/100 disk are included. The sign convention is
proved through the original conjugating signedSwap, and the normal disk is
unchanged. `boundaryMap_originalBand` proves this on the original actual S3,
not an abstract or newly selected parent comparison.

The two full feet use ONE common explicit function. For -3<=y<=3 put

    s(y)=(1+sqrt(9+8y^2))/(1+y^2),
    kappa(y)=((1-s(y))/3) + i*s(y)*y/3.

The image feet are (kappa(y),n) and
signedSwap b(-conj(kappa(y)),n). The map kappa is a proved homeomorphism onto
the closed left semicircle, with inverse 3 Im(q)/(1-3 Re(q)); kappa(+/-3)=+/-i.
This is a complete foot parameterization, not just matching two endpoint
centers. `normalized_band_foot_cover` proves that each transformed band plus
its entire foot covers the complete corresponding signed coordinate solid
torus at the ORIGINAL radius1/8. It is not a statement about linking numbers
or an identification with the independent Whitehead target.

The generator is transported by the same H on every original cut cylinder
point. `ballMap_actual_finite_generator` restricts that exact formula to the
literal finite tubeRadius. `cutMap_local_generator` proves both local pieces
pointwise fixed. No claim is made that the outside pieces or their full
seam action are fixed or already extended across an attaching handle.

## What the construction does not establish

It does not map these standard signed bands to mixedBand, nor give a common
map from the normalized feet to the actual target cap feet. It does not
supply the full target generator equation. In particular it is not legitimate
to compose with the existing noncanonical dumbbell straightening and invent
an outer-band formula. That route still has exactly the missing restriction
that008 exposed, even though the source bands now have simpler coordinates.

A core-only stereographic/Hopf-circle placement was considered as a next
construction. It would leave the full transverse disks, two closing feet,
and the intervening generator uncontrolled. Such a core map would not
satisfy the current consumer, so no recognition conclusion or conditional
certificate is manufactured from it. The remaining construction must mix
coordinates while retaining ALL those simultaneous restrictions; the radial
angular normalization alone cannot supply that map.

The precise next unresolved map is G from this same normalized cut-boundary
configuration to the target product-cut boundary, satisfying all three whole
restrictions listed in SPEC.md. It must be constructed, with its inverse;
there is no G hypothesis in any proved010 declaration. Its band equation
must use the actual mixedBand, not a target defined as G's image. After its
proved descent, compose with frozen009 ambient.symm, prove the final retained
framing effect, and apply adjunctionHomeomorph plus filledToReference on the
SAME original filling. None of those closure steps is claimed here.
