# Actual whole-arc and endpoint realization

The current proof batch consists of the 11 files in `source-freeze-current.json`.
All maps are constructed from the given smooth parametrizations and their actual derivatives.
There is no assumed normal frame, assumed whole-arc chart, or assumed endpoint matching chart.

## Main proved terminals

`WholeMatchedArc.exists_whole_matched_arc` is in namespace
`Poincare4D.CleanArcRealization` (the file name is not another namespace).
Its actual inputs are:

- a smooth auxiliary surface parametrization `β : ℂ → ℂ × ℂ`;
- injectivity of `t ↦ β t` on `[0,1]` and injectivity of `Dβ` along this arc;
- the actual initial sheet `f₀`, its point equality `f₀ 0 = β 0`, and transverse derivative ranges;
- the actual exit sheet `f₁`, its transverse direction `Df₁(I)`, and the actual shared curve germ `f₁(u) = β(1+i*u)`.

It constructs the same actual four-dimensional `PartialDiffeomorph D`, a positive uniform tube width, a genuine real-linear source reparametrization `K`, and an actual vector `n`. They satisfy:

- `D(z,0) = β z` for the entire zero-normal surface parametrization;
- every closed normal box of the proved uniform width along the entire `[0,1]` arc lies in `D.source`;
- near the initial endpoint, `D(0,w) = f₀(K w)` as a full complex-parameter germ;
- near the exit endpoint, `D(1+i*u,v) = f₁(u+i*v)` as a full complex-parameter germ.

The exit formula is built as

`β(p₁) + f₁(Im p₁ + i*Re p₂) - f₁(Im p₁) + Im p₂ • n`.

Subtracting the actual same boundary curve makes the entire zero-normal surface fixed. It does not replace the boundary curve by its tangent line.

`exists_source_boundary_normalization` then constructs the missing two-dimensional source correction. For a genuine smooth embedded regular source arc `α`, a genuine smooth source-boundary curve `γ` with `γ 0 = α 1`, and linearly independent endpoint velocities, it constructs a nonzero real `c` and an actual globally smooth `PartialDiffeomorph σ` with

`σ(t) = α(t)` and `σ(1+i*u) = γ(c*u)`

for all real parameters. A uniform closed source strip belongs to its source. Thus `δ ∘ σ` can retain the actual disk-boundary curve; the required boundary reparametrization is explicitly `u ↦ c*u`, rather than an unrecorded change of marks.

## Construction

1. `PlanarArcStrip`: explicit regular source strip, compact IFT extraction.
2. `TangentSweepAvoidance`: the actual tangent sweep has real dimension three in four-space, hence zero Haar measure. It supplies a constant genuinely transverse vector.
3. `VolumeComplement`: an actual determinant covector and its coordinate dual give the second smooth transverse vector; positivity is a sum of four squares.
4. `WholeArcThickening`: the explicit four-dimensional map and its actual invertible derivative along the entire arc.
5. `EndpointPairCharts`: separate simultaneous charts constructed from the two actual sheet parametrizations.
6. `EndpointNormalGauge`: an actual constant complex normal gauge, an actual initial-sheet source reparametrization, and invertible tangent-shear interpolation.
7. `EndpointGermPatch`: actual nonlinear cutoff patching. Openness of injective linear maps plus compactness of the interpolation parameter gives a uniform nondegenerate window.
8. `StartEndpointPatch`: consumes the actual transverse starting sheet, deriving rather than assuming its matching first jet.
9. `ExitEndpointPatch`: consumes the actual transverse exit direction, deriving rather than assuming its normal gauge and nonlinear germ.
10. `WholeMatchedArc`: both endpoint patches and compact injectivity yield the same whole-arc chart.
11. `SourceBoundaryNormalization`: the analogous actual two-dimensional endpoint correction, with its entire boundary parameter formula.

## Verification and precise remaining scope

`evidence-current/verification.json` records fresh objects for all 11 whole sources and 14 selected terminal axiom queries. The allowed axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`. This is the deliberately bounded research gate requested by the parent task, not an all-public declaration or recursive-header audit.

This proves the Euclidean whole-arc and endpoint construction. It does not yet assert a whole-arc chart in an arbitrary ambient manifold. The parallel-transport/local-addition construction is assigned separately. A source arc and its boundary parametrization are genuine smooth input maps; their existence from generic immersed-disk geometry is not encoded as a desired chart field.

The whole-time Casson trace still needs an actual size/inclusion argument inside the resulting chart, including endpoint longitudinal overshoot. Remote pieces of the original immersion must also be excluded using the actual clean-arc preimage condition and properness/closedness. Those facts are not consequences of the chart theorem alone. This batch makes no claim of general Lemma 3.1, preferred framing, or the original Poincaré theorem.

The small `*Probe.lean` files are exploratory interface probes and are not part of the frozen proof batch or its verification.
