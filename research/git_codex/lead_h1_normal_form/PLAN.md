# HNF construction plan — frozen target unchanged

The original theorem and HA0c remain OPEN. No final theorem is asserted by this plan.
The construction below avoids assuming a group law or injectivity for CollarData.fflow:
its frozen fields provide neither. The collar is used only through tube containment in C.G.

## 1. Quantitative sign control from the given tube
For each site put F(x,z)=N.ρ(T.tube i (x,z))-N.c.
On the closed core F(x,0)<0 for |x|<1 (in the mixed half-space when relevant),
and F(x,z)=0 at |x|=1 by T.adapted. At |x|=1,z=0 the radial derivative is positive
by S.transverse and agreement of the tube and core. Compactness of the attaching sphere
(or hemisphere) and continuity of the derivative should give a uniform annulus
1-a<|x|<1+a, |z|<b with positive radial derivative. On the inner compact region
|x|<=1-a, F(x,0)<0; shrinking b gives F(x,z)<0. Radial integration from the sphere
then gives the exact equivalence F(x,z)>=0 iff |x|>=1 throughout |x|<1+a, |z|<b.
All half-space restrictions must be retained. This is an unproved analytic obligation,
not a conclusion available directly from the source fields. Derivatives are within the
model domain; transferring them to the core and proving uniformity at faces require care.

## 2. Explicit change of coordinates; all radius-40 points handled
Let q=x/sqrt(1+|z|^2), and choose 0<delta<min(b/41,1/2). Choose 0<a<1 small enough for §1.
Take a smooth nonnegative cutoff chi with chi(t)=0 for t<=0 and chi(t)=1 for t>=1.
Set d(r)=exp(-((r-1)/e)*chi((r-1)/e)), with 0<e<a/2,
and H(r)=integral from 0 to r of d(t) dt. Then H(r)=r for r<=1, H'>0,
and H(r)<1+2e for r>1 (the tail after 1+e is exponential).
Set R(q)=q for q=0 and R(q)=H(|q|)q/|q| otherwise.
R is smooth because it is the identity near 0; it fixes the entire unit ball,
preserves radial order, and sends every finite radius into |R(q)|<1+a.
Define Psi(x,z)=(R(q),delta*z). Both coordinates remain in the original radius-40
model region, and Psi preserves each model face and its complement.
The identity |q|^2-1=mu0(x,z)/(1+|z|^2), together with strict monotonicity of H,
gives exact normal form. In particular points far from the frontier are treated by
uniform negativity on the inner compact core; no flow outside its allowed band is used.
The formula fixes (x,0) for |x|<=1 exactly.

## 3. Inverse, embedding, strata and immersion
Recover z=z'/delta, recover q=R^{-1}(x') by the increasing scalar inverse H^{-1},
and set x=sqrt(1+|z|^2)*q. This is a smooth inverse on the relatively open image.
Extend it arbitrarily outside that image to obtain the globally typed inverse field.
The model change is a diffeomorphism onto a relatively open subset of the original
model domain, including its boundary face. Thus chart=T.tube i o Psi is smooth,
is injective, has open image, and has smooth inverse Psi^{-1} o T.inv i.
Left inverse plus the unique-differentiability of the convex model region gives the
mfderivWithin immersion, including radius-40 edges and half-space faces. This derivative
step needs a separate Lean argument; open-image smoothness alone is not an immersion proof.
Core identity, face and off-face fields transfer through Psi. The chart image lies in
the old tube image, giving disjointness and containment in C.G subset O without flowing
out of a tube. Composition with arbitrary fflow would not give this containment.

## 4. Bounded formal decomposition
HNFStatements: freeze (A) uniform tube sign control, (B) compressed coordinate embedding
with smooth left inverse and derivative injectivity, and their exact target predicates.
HNFAlgebra: denominator/radial-sign and collar-level correction identities.
HNFAssembly: construct HandleModelR21 from A and B; this is explicitly conditional.
HNFAudit: throwing all-owned axiom gate allowing only propext, Classical.choice, Quot.sound.
Try the analytic suppliers after the algebra/assembly. If they cannot be discharged,
record their exact signatures and the earliest failed proof step; no replacement or
weakening of handleNormalFormTarget and no claim of unconditional completion.

Every official module <=300 proof lines (statements <=400). Probe first, <=3 official
attempts per module, watchdog 240s/8GiB. HANDOFF.md updated after every official module.
