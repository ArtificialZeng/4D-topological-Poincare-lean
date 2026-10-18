# Actual finite-kink normal germs

This frozen batch works for every `n : ℕ` and independent
`sign : Fin n → Bool`, including `n = 0`. It consumes the four frozen actual
push-off sources in `../finite_normal_push_off`; it does not replace them or
change canonical sources.

| Source | Public declarations | Result |
| --- | ---: | --- |
| `FiniteNormalCharts.lean` | 33 | Actual outside/local ambient open embeddings, genuine source charts, entire pushed/core affine formulas and inverse coordinates at every kink, and the ordered crossing derivative frame. |
| `FiniteZeroGerms.lean` | 18 | Natural hypotheses imply genuine outside neighborhoods at every zero; whole-neighborhood graph/core formulas and inverse readouts; their actual ordered derivative determinant. |

All public names are in `Poincare4D.FiniteNormalGerms`.

## Ambient and source charts

`outsideSource n` is the literal free base in the outside piece times the
strict normal disk: the base norm is less than `outerRadius n`, and its
distance from every hole center is greater than `portRadius`.
`outsideChart sign` is its actual outside inclusion in the finite quotient.
`isOpenEmbedding_outsideChart` follows from actual off-trace quotient
openness. It does not take ambient chart recognition as an input.

For every kink `k`, `localChart sign k` sends the actual strict physical
cross through `closedPlumbingHomeomorph.symm` and the finite local inclusion.
`localLift_misses_ports` proves that this entire domain misses every finite
attaching trace, and `isOpenEmbedding_localChart` then follows from the
genuine child-off-trace embedding. No global open embedding of a whole
closed local piece is asserted.

`holeSourceChart` is actual translation by the appropriate finite hole
center. It is an open embedding into the original source disk.
`pushOff_holeSourceChart` on the entire radius-`normalRadius` open disk and
`core_holeSourceChart` on the entire radius-`portRadius` open disk identify
the actual maps with their affine sheets in `localChart`. The corresponding
`*_hole_inverse` statements read these coordinates back through the actual
range homeomorphism. `displacedCorePoint_holeSourceChart` identifies the exact
opposite-sheet source parameter, not only an abstract tangent plane.

`intersectionFrame` is the coproduct of the real derivatives of these two
affine maps, in push-off/core order, at their classified source parameters.
Its determinant is `if sign k then -1 else 1`, proved using the existing
derivatives of the actual signed-swap formulas. It is not a sign assigned to
the kink by definition.

## Zeros of variable normal fields

The input field is continuous on the entire closed source disk and bounded
by the actual normal radius. It has the same nonzero value `w` on every
complete closed hole, and is nonzero on the outer boundary. These natural
conditions imply every zero has strict outer-radius and strict hole-distance
margins. `exists_zero_chart_ball` then constructs a real positive-radius
open source ball on which both the graph and original zero-normal core lie
in `outsideSource n`.

`exists_zero_outside_germs` gives the actual pushed map and original core on
that entire ball. `push_outside_inverse` and `core_outside_inverse` show their
inverse ambient coordinates are exactly `(z, f z)` and `(z, 0)`.
Thus `outsideDerivativeFrame` is read from those actual coordinate
representatives. At a differentiability point,
`outsideDerivativeFrame_eq` identifies it with the proved `graphFrame` of
`fderiv ℝ f z`, and `det_outsideDerivativeFrame` proves its determinant is
the real determinant of that field derivative. A nonzero derivative
determinant yields `bijective_outsideDerivativeFrame`.

The hypotheses do not include a desired zero location, an open neighborhood,
an intersection sign, or differentiability away from the selected zero.
Finite zeros are not needed for this local result. The whole-hole field
formula `push_holeSourceChart` connects the same variable field to the
actual crossing charts.

## Verification and scope

`source-freeze.json` records the two proof-source hashes and all four raw
dependency hashes. `verify.py` compiles those four dependencies and both
new complete sources into fresh author-owned objects with official Lean
4.35.0, then queries all 51 public declarations and checks the complete
actual import-header closure, configs and hashes. The terminal result is
retained in `evidence/verification.json`.

The author gate passed with empty diagnostics for all six rebuilt sources,
all 51 queries using only `Classical.choice`, `Quot.sound`, and `propext`,
5,059 actual import-header sources and 5,096 unchanged tracked hashes,
and no forbidden tokens or unresolved imports.

This batch supplies actual local geometry and ordered derivative
determinants. It does not prove a globally oriented finite atlas, a signed
intersection sum, invariance under perturbation, or preferred framing.
Independent review is required before integration.
