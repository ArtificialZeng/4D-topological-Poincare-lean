# Actual local plumbing in the polynomial crossing chart

`Poincare4D.PlumbingCrossingChart` connects the actual compact local plumbing
quotient from `KinkyPlumbing` to the actual smooth ambient crossing chart of
the global polynomial sphere core. It fixes the normal radius at `1/8` and
the base radius at `1/4`.

`coordinates` applies `Complex.orthonormalBasisOneI.repr` to each complex
factor. For every point in the complete compact physical crossing, the sum
of the resulting two Euclidean-plane vectors has norm at most `3/8`. Thus
the entire crossing lies strictly inside the positive-root source domain of
`KinkNormalCrossingChart`; no pointwise or future chart-containment premise
is imposed.

The actual map `embedding s negative` is the composition of the actual compact
quotient realization, these coordinate maps, and the actual ambient crossing
map. For nonzero `s`, `inverse_embedding` recovers its physical coordinates
using the actual inverse crossing map. This proves injectivity. Continuity
on the entire compact quotient then proves `isClosedEmbedding_embedding`.
The actual physical and embedded ranges are also identified exactly with
the full compact crossing and its explicit coordinate-chart image.

The left closed core maps exactly to the actual northern polynomial sphere
branch. The right closed core maps exactly to the actual southern branch
with parameter `repr(planeTwist negative z)`. The code states the actual
coordinate exchange on the right piece: its first physical coordinate is
the twist of the old normal coordinate, and its second is the twist of the
old base coordinate. For `negative=false` the twist is the identity; for
`negative=true` it is actual complex conjugation. These facts are pointwise
identities, not decorative sign labels.

Both outer solid-torus markings are defined in the actual quotient. Their
embedded formulas and their recovered inverse-chart coordinates are proved
exactly. The left marking recovers `(repr base, repr normal)`; the right
marking recovers `(repr(twist normal), repr(twist base))`.

The real polynomial parameter `s` and the plumbing parameter `negative` are
independent. This module does not equate their oriented signs, compute a
matching framing, compare a global regular neighborhood or global compact
self-plumbing to the sphere core, or assert a complete kinky-handle or
Casson-tower recognition theorem.

Lean 4.35.0-rc3 builds the module in 3408 jobs with zero warnings. All 41 public
declarations, including both type abbreviations, pass the axiom audit with
only `propext`, `Classical.choice`, and `Quot.sound`. The source has no `sorry`
and adds no axiom. Source hashes, commands, and logs are recorded here.
