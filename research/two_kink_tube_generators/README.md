# Actual tube centers represent the specified kink circles, positively

The four new frozen research sources consume the canonical 238-module
chain, including the actual two disjoint boundary tubes, the complete core
fiber theorem, both constructed strong deformation retracts and the actual
real-axis connector circles. Earlier frozen and canonical sources are
unchanged. Namespace: `Poincare4D.TwoKinkTubeGenerators`.

The final theorem has no extra geometric hypotheses:

```lean
centerCircle_homotopic_canonicalCircle (sign : Bool → Bool) (k : Bool) :
  (TwoKinkGeneratorTubes.coreCircle sign k).Homotopic
    (TwoKinkCoreCircles.circleMap sign k)
```

This is a genuine free homotopy in the actual whole two-kink quotient to
the specified canonical circle in its **positive** direction. There is
also a homotopy entirely inside the actual core image:

```lean
projectedCoreCircle_homotopic_connectorCircle (sign : Bool → Bool) (k : Bool) :
  (TwoKinkGeneratorTubes.projectedCoreCircle sign k).Homotopic
    (connectorCircle sign k)
```

The latter circle is explicitly proved to become
`TwoKinkCoreCircles.circleMap sign k` under the actual core inclusion. No
homotopy, degree, winding, generator property or preferred framing is an
input. The statements hold for arbitrary independent choices of both
plumbing signs.

## Local arc, including the negative phase

`LocalArcProjection.lean` calculates the actual zero-transverse local
coordinates. The positive arc has both phases `π/2`. The negative arc is
the existing explicit shear at `(s,0,0)`. Its first and last radial pieces
have phases `π/2` and `3π/2`; its middle phase piece has equal radii `r`.
The actual local axes retraction has zero coefficient for both coordinates
when those radii agree, hence vanishes exactly throughout that middle
piece. On the radial pieces its surviving coordinates are purely imaginary.
All joins are included by the proved non-strict piece formulas. The proof
covers every real local parameter, so the actual longitudinal interval
needs no hidden restriction or excluded seam case.

The actual signed local-port swap is included before the local retraction.
The retraction commutes with that physical signed interchange. Its twist
is identity or complex conjugation, both preserving zero real part. Thus
the exact local homotopy of the real quotient, not an idealized drawing,
has the required imaginary surviving axes for either sign.

`CoreGraphCollapse.lean` defines the actual endpoint of the already
constructed core-to-real-interval homotopy. It proves the exact source
formula for this endpoint on every actual core disk point. Each local-axis
point with zero real part is the actual disk image of a translated hole
point; clamping its real part sends it to that same hole center. The exact
proved center identification then sends the entire local half of the
projected tube circle to the single double point of kink `k`.

## Outside arc and its direction

`OutsideArcProjection.lean` first proves the quantitative bound
`|squeeze x| ≤ 1/2` whenever `|x| ≤ 1`. It constructs the actual continuous
map `outsideParameter : C(I,I)` with value

```text
α(t) = 1/2 + squeeze(1 - 2*smoothstep(1-t)).
```

Its range in the unit interval and the exact values `α(0)=0`, `α(1)=1`
are calculated from the definitions. The outside half of the projected
circle is proved to be an actual source-disk point. Its graph projection
is exactly the canonical connector of kink `k` at parameter `α(t)`.
This uses the precise shifted real coordinate and proves that the outer
clamp is inactive, including the four extreme source centers.

The direction is easy to misidentify from the old one-kink convention.
Old side `false` has center `+1`; the new canonical connector starts at
`groupCenter k-1/2`. The signed port swap and the outside return path
combine so the new outside half runs from that new lower center to the
upper center. The computed endpoint values above certify the positive
comparison. It is not inferred from a name or an assumed winding number.

## Actual homotopy, not only a source sketch

`TubeGeneratorHomotopy.lean` builds the canonical connector loop in the
actual core image and checks its inclusion pointwise against the existing
canonical `circleMap`. The entire collapsed projected circle is proved
equal to `pathToCircle` of a stationary first half followed by the canonical
loop reparameterized by `α`. This equality checks both circle halves using
the actual interval-to-circle quotient, including endpoints and midpoint.

The actual core graph homotopy first joins the projected tube circle to
that collapsed map. `Path.Homotopic.refl_trans` removes the stationary
half. The explicit endpoint-preserving `Path.Homotopy.reparam` then joins
the reparameterized canonical loop to the canonical loop. These operations
produce a homotopy inside the actual core. Finally the original whole-space
core homotopy joins the unprojected actual tube center to its projection;
composition with the literal core inclusion gives the terminal theorem.

This batch proves free homotopy. It does not claim equality of based loops
at different physical basepoints, a preferred choice of basepoint connector,
a based free-basis theorem, preferred zero framing, arbitrary finite
branching, Casson-handle standardness, or the final Poincaré homeomorphism.
Those can consume the present actual free-homotopy result where appropriate.

## Verification and freeze

Run from the workspace:

```text
python3 research/two_kink_tube_generators/verify.py
```

The author gate fresh-compiles all four complete sources in dependency
order with official Lean 4.35.0 and queries every public declaration.
`evidence/verification.json` records commands, empty full-source logs,
public queries, actual import-header closure and before/after source hashes.
`source-freeze.json` records the four final hashes. Independent peer review
is separate from this author gate.

Author gate final result: **PASS**. All four entire-source logs are empty;
all **37** public declarations (**9+8+11+9** in build order) have only
`propext`, `Classical.choice`, `Quot.sound`. There are no forbidden proof
tokens or unresolved imports. All **5,067** recursively resolved actual
import-header source hashes stayed fixed throughout the gate. No proof
source changed after the recorded final freeze.
