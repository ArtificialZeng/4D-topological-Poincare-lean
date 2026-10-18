# Actual global plumbing disk push-off

This module pastes the literal outside product `(x,w)` and the two actual local
plumbing sheets `(z,w)` and `signedSwap (z,w)` on the same three closed source
pieces as `GlobalPlumbingCore.core`. The port coherence is proved, the family
is jointly continuous, its zero value is exactly the canonical core, and its
outer circle is exactly `outerMark (z,w)`.

For every nonzero `w` in the closed normal disk, `pushOff_eq_core_iff` classifies
all ordered source pairs: the push-off source is one of the two original hole
centers, and the core source lies on the opposite hole at `center + planeTwist w`.
The source point stays inside that hole because normalRadius < portRadius.
The proof uses the actual quotient equality characterization and excludes all
outside and seam collisions. `intersection_eq_pair` and `pushOff_centers_ne`
show that the two quotient intersection points are distinct.

This is the geometric intersection set needed before a signed framing
calculation. No global orientation, signed intersection invariant, relative
Euler number, preferred longitude, or zero-framing conclusion is asserted.
The two counts must still be connected to globally compatible orientations
and the effect of boundary twists on a genuine relative invariant.

Author verification: `evidence/verification.json`; source freeze:
`source-freeze.json`. Independent verification is required before integration.

Independent review: `../global_plumbing_push_off_peer_review/REPORT.md` and its `evidence/verification.json`, PASS. Integrated into canonical358 after author and independent gates; unified Lean 4.35.0 build and all 6182 requested axiom queries passed.
