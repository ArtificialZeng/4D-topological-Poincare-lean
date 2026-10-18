# Independent review: actual two-kink fundamental group

Root independently read all seven frozen proof sources, checked their geometric
meaning, and compiled every complete source into this review's fresh object
directory with official Lean 4.35.0. No author proof source was edited. The
118 public declarations were queried in source order; all queries passed and
use only `propext`, `Classical.choice`, and `Quot.sound`. Each source compilation
had empty diagnostics. The 4,283 actual import-header source files plus package
configuration and provenance inputs give 4,318 recorded hashes, unchanged across
the check. The frozen sources match; no forbidden proof tokens or unresolved
imports were found. See `evidence/verification.json` and the full logs.

## Meaning of the theorem

`freeGroupEquivActual sign` is an isomorphism from `FreeGroup Bool` to the
fundamental group of the actual canonical `TwoKinkPlumbing.Space sign`, based at
the image of zero in the actual pinched-interval model. No freeness, open-cover
contractibility, or circle-equivalence assumption is supplied by the caller.

The bridge coordinate descends the real clamp to the exact two-pair quotient.
Both strict inverse images are open and cover the quotient. Their intersection
is homeomorphic to the actual open real bridge interval: the inverse equation
is checked on every quotient representative. The quotient maps on the sides
are genuine open restrictions. Their motions preserve every actual identified
pair and use the quotient-product lifting theorem for joint continuity in
time and space. The circle coordinates are actual reduction modulo one, and
both circle-equivalence composites are proved.

The reference van Kampen theorem is applied to this constructed cover. Its
factors use the actual circle maps and the explicit bridge paths. The standard
circle generator is checked to have index positive one using its actual lift
from zero to one in the real covering. The coproduct/free-group map and the
whole-space homotopy equivalence then yield the claimed isomorphism. No
dimension-dependent manifold theorem is being used in this group calculation.

`freeGroupEquivActual_generator_loop` identifies each free letter with the
displayed bridge–circle–reversed-bridge loop. `actual_middle_arc` identifies its
middle segment with the previously constructed concrete core circle at every
parameter. The bridge on the left ends at the nearer representative of its
double point; its equality with the circle's starting endpoint uses the exact
identified pair rather than equality of real coordinates.

## Scope and remaining obligations

This proves the free rank-two fundamental group and its precise geometric
core generators for the actual compact two-kink block, for every pair of
signs. It is not a preferred framing calculation, a theorem about arbitrary
finite branching, an ambient insertion theorem, or a proof of the original
four-dimensional Poincaré endpoint. The independent boundary tube homotopy
batch and an explicit basepoint-path comparison are separate consumers.

The adapted circle-covering argument preserves its reference copyright and
Apache-2.0 notice; the original source hashes are included in the author's
README and this review's input hashes. The incompatible, unneeded upstream
loop-power modules are not imported or altered by this proof.
