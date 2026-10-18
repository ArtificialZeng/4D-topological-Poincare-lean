# Exact construction and tests

Only resume-011 is writable. Frozen010 is author-complete, not independently
accepted at the start of this run. Accepted009 peer objects are the prerequisite
for mixedBand and its actual ambient/filling inverse. All independent target
objects, corrected parameterization, ZeroFraming and original filling stay fixed.

The output still required is a single ambient boundary homeomorphism G with
inverse, satisfying, on the actual physical S3 after source010 normalization:

* G(normalize(normalizedBand b side p)) = mixedBand b side p, for ALL closed
  normal parameters, including the center, rim and both endpoint disks;
* G(normalize(normalizedFoot b side x)) = feet side (T x), with ONE whole
  homeomorphism T : Cocore ≃ₜ RadialBody (1/2), not two independent end maps;
* G(normalized actual cutTube at finite tubeRadius) = an actual seam action,
  compatible with T at both ends and extended by an actual handle map B.

Radial extension and the actual original fold must give an ambient map of the
same K. Conjugate using only proved full restrictions of parentComparison,
then compose with accepted009 ambient.symm to recover correctedCandidate.
The full retained reparameterization and its preferred-framing effect must be
proved, followed by both adjunction gluing equations on the SAME filling.
There is no wanted ambient map, collar, isotopy or recognition input.

Construction being tested: normalize the two signed coordinate solid tori
using normalized_band_foot_cover, then use a common projective chart on S3
and a transverse correction to the two explicitly placed target bands. The
full target normal coordinates, for original X=(1+a)Re(q), Y=(1+a)Im(q), are

  t = side + 3 X/4,
  8 Re(w)-4 = Y,
  8 Im(w) = eps*((1-weight(t))*X*Y
                       +weight(t)*(4/3)*(1/2-side)*Y)-c.

Thus the inverse on either placed band must recover X=(4/3)(t-side), Y, then
q=(X+iY)/sqrt(X²+Y²), a=sqrt(X²+Y²)-1 and the displayed c. The same polynomial
normal correction must be used on both bands. At the ends weight=0 and X=0,
so the two side formulas have the SAME full endpoint disk action, not merely
the same center. A collar across an end must turn negative signed t into
inward radial depth in the target foot; extending it to the entire foot is
an additional real requirement.

The actual generator is not an abstract unknotted arc: its outside base is
BoundaryPeriodicOutside.gamma, its normal is radius*exp(i*normalAngle), and
its middle disk is

  y(u)=(7/16)cos(u/2)-u/4,
  n(v)=(1/8)exp(i*(pi/2+v)).

All four original quarter-arcs and the whole finite transverse disk must be
transported. In particular the parameterized endpoint map is not determined
by an arbitrary straightening of the underlying two circles.

First inverse test: a radial GL(4,R) map on S3 preserves antipodal pairs.
The source normalized band endpoint centers are antipodal on each coordinate
circle, whereas the desired target projected endpoints generally are not.
Therefore an uncorrected linear/projective placement is insufficient even
before thick disks and the generator. Any such calibration must include a
proved angular reparameterization and a complete transverse correction.
A core-only calibration will not be reported as recognition or as the final
producer. If a formula fails a whole-piece equation, record that literal
equation and repair the construction rather than assuming its extension.
