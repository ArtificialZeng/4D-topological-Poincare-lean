# Independent review: actual boundary-compatible proper seed

FINAL PASS for the frozen `BoundaryCompatibleSeed.lean` source, SHA-256
`47de4b33c0d33f64882d344dfc08c5af60be14ec70e6569669d9bf34c25e8824`.
The entire source, including all private cutoff and smoothness arguments,
was read. A new independent object was built with official Lean 4.35.0 and
zero diagnostics. Compiled ownership census and all seven public axiom
queries pass with only `propext`, `Classical.choice`, and `Quot.sound`.
The seven include both generated local chart/manifold instances. No author
BoundaryCompatibleSeed object was used. Session 48237 completed exit 0.

The space is the same literal open capped subset of P times the closed unit
interval. Its bottom is all of P at height zero and its top is U at height
one. The existing capped atlas and manifold-with-boundary structure are
used; no boundarylessness, presumed collar or extension certificate is input.
The assumptions are an actual smooth proper seed, two smooth end functions
within distance one of its restrictions, and the stated topological/smooth
structures and second countability on P.

The proof identifies both full end ranges with the closed height-zero and
height-one sets. The allowed bottom region is the actual open set where
height is below 1/4 and the proposed product formula differs from the seed
by less than two. The top uses base in U, height above 3/4, and the analogous
error bound. These sets contain their entire respective ends and are
disjoint. They are not assumed uniform-width collars.

The cutoff helper applies genuine smooth separation of the two closed sets.
It produces a smooth [0,1]-valued cutoff equal to one on an actual open
neighborhood of the prescribed full end, with topological support contained
in its allowed region. The support assertion is justified by an OPEN zero
neighborhood of the region's complement and closure minimality, rather than
by zero values alone.

The bottom product formula is globally smooth. The top formula is only
defined geometrically when the base belongs to U; its arbitrary zero value
elsewhere is never claimed smooth. Its cutoff product is proved globally
smooth using the actual support containment and smoothness on that open
base-U domain. Thus the zero extension across its outside region is valid.

The two corrections have disjoint support regions. At any point at most one
can be nonzero, so the final function stays within distance two of the
original seed. This uniform global estimate, together with continuity,
proves actual properness by compact-preimage containment. On the returned
open neighborhoods the correction cancels the seed exactly, producing
fBottom(base)+height and fTop(base)+(1-height), respectively. Restricting to
the full ends gives the exact requested two functions.

The independent gate re-resolves all 5,597 import-header sources including
implicit Init, and checks 47,269 selected old cache/loader artifacts plus
its recorded controls before and after. Prior research dependencies are
matched to accepted independent evidence; existing pinned library objects
are reused, not advertised as a new whole-library build. Author source,
environment and verification records remain unchanged. Detailed evidence is
in `evidence/verification.json`, the census, axiom log, and hash manifests.

This is the genuine boundary-compatible proper seed producer. It does not
itself prove noncriticality of the two product formulas, perform the global
interior Morse correction, construct smoothing on a topological puncture,
or prove handle cancellation, Casson standardness or the original theorem.
