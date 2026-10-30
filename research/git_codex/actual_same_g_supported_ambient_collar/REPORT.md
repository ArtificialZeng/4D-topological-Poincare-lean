# Actual SAME-X supported ambient collar

Task: CX-SAME-G-SUPPORTED-AMBIENT-COLLAR. Author scope is exclusively
`actual_same_g_supported_ambient_collar`. Parent hosts all Git commits.

## Exact claim

The frozen raw target is `sameGSupportedAmbientCollarTarget` in
`source/SameGAmbientTarget.lean`, fixed at Git
`3a874281522bbb811760b9967df786a1c6b81cfd`.

Inputs are the existing original cap/g/C/P/G/c/beta/a/S/R/U, the retained
`hfree : G.jets.free.H = G.H`, and the SAME `Dov : SameGMarkedOverlap ...`.
Neither a successful coordinate isotopy nor a successful ambient extension is
an input. No openness hypothesis on U is added.

Output is a genuine family H of global smooth diffeomorphisms on the SAME X.
H and its inverse are jointly manifold-smooth, H at zero is the identity, and
one literal compact support `Dov.chart '' D.support` lies in the SAME U for
every real time in both directions. The entire original unit capcircle is
fixed pointwise for all real times, also by the inverses.

For every original unit theta, every w in the whole closed normal disk of the
output radius, and every t in [0,1], the exact equation is

```
H_t (G.H (fibreNormalJet Dov.coordinates (theta,w))) =
  G.H (annularJetFamily Dov.coordinates (t,(theta,w))).
```

At t=1 the right side is literally the original
`markedBoundaryPhysical c beta (theta,w)`. No source point is relabelled. The
initial family is `G.H(theta,A(theta)w)` for the actual normal operator A of
the SAME nonlinear Xi; it is not replaced by `G.H(theta,w)`.

## Actual construction and difficult carrier step

`SameGAmbientNative` supplies the OPEN original annulus, actual Xi smoothness,
native derivative invertibility, compact unit circle and exact tube V hypotheses
from the existing Dov. It invokes the proved compact-supported coordinate
producer from packet 02f64a5c. The generic ambient extension uses the existing
DG `PartialDiffeomorph.exists_diffeomorph_family_extension`; the extension/gluing
proof is reused, not reimplemented.

The coordinate packet's type does not retain an explicit initial-trace-in-V
field. A normal jet cannot simply be asserted to remain inside the chart.
The actual proof instead uses the terminal equation
`Phi_1(J_f(p)) = Xi(p)`. The full closed supported core lies in the original
Xi domain, so `Dov.coordinates_in_tube` proves that Xi(p) lies in the actual
chart source. The proved inverse invariance of this source then puts J_f(p)
inside it. This establishes physical conjugation and tracking at the entire
original supported radius, without changing a witness or shrinking to an
unrelated native room. The output sigma is exactly D.sigma and is strictly
smaller than the original child radius; all typed tube/child/support radii are
kept distinct.

The support inclusion in U uses the exact chart map, actual tube image-in-U
field and hfree. The fixed-circle statement uses the entire zero-plane fixed
property together with the original cap-zero identity.

## Files and validation

1. `SameGAmbientTarget`: exact frozen raw and output structure.
2. `SameGAmbientNative`: actual analytic/compact/tube inputs and terminal/inverse
   carrier control.
3. `SameGAmbientCore`: actual original instantiation, with a separately named
   `_of_extension` intermediate theorem, plus a supplied-coordinate factory
   with literal output-coordinate and image-support equalities.
4. `SameGAmbientMain`: supplies the proved generic extension producer, eliminating
   the intermediate successful extension hypothesis. It also exports an
   unconditional supplied-coordinate factory for a later safe-carrier consumer.
5. `AuditSameGAmbient`: all-owned std3/safety, actual dependency closure, exact
   frozen target type and seventeen actual supplier checks.

The public reusable factory is
`sameGSupportedAmbientCollar_of_coordinate hfree Dov D`. It returns
`exists B, B.coordinate = D and B.support = Dov.chart image D.support`.
Its coordinate input may come from a later smaller safe carrier, after an
explicit support-in-tube weakening. This does not retroactively protect the
current broad-support output.

Final status: COMPLETE as an author-compiled bounded packet. Final receipts
Target002 / Native004 / Core002 / Main001 / Audit001 are all exit-zero with
zero warnings. The gate reports ALL45/private0/generated4, actual closure51574,
std3, seventeen real suppliers and one exact frozen target supplied. The scoped
new ambient-collar task went from 0% to 100%; this is not a percentage for the
whole Poincare formalization.

Final author validation is recorded by `VERIFICATION.json` and the exact
source-bound official Lean 4.35 receipts under `build/`. The wrapper retains
the inherited finite 240-second/8-GiB per-invocation guards. Failed attempts
are retained. Imported provider source/object/receipt pins are recorded in
`environment/explicit_providers.json`; the existing loaded DG extension object
is recorded separately with no fabricated fresh library source-bound receipt.

## Honest remaining frontier

This packet proves the original supported ambient collar, retaining its actual
normal loop. It does not show that this loop contracts or that the specified
Whitney framing has zero obstruction. Bare Dov provides no global exclusion
data showing that all of the whole cap or other-g trajectories avoid the
support, so their pointwise protection is not claimed. A stronger relative
consumer must supply that actual geometry.

It does not identify a complete marked relative standard block, supply
embedded Whitney disks/DET, prove infinite Casson standardness or controlled
shrinking, perform actual handle cancellation, identify the SAME W product,
or complete the original 4D topological Poincare theorem. Source compilation
and the owned gate are author evidence; independent semantic review of this
new assembly is separate and pending.
