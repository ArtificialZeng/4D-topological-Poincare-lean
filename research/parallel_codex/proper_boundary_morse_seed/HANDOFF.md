# Same-W boundary-compatible proper seed — AUTHOR FINAL PASS

`BoundaryCompatibleSeed.lean` constructs the requested end extension on the
literal `ProperCobordism.CappedCylinder U`, using exactly
`CappedBoundary.cappedChartedSpace U`. The proof source and environment are
frozen. No canonical, upstream, other-author, or previously frozen file was
edited.

## Exact interface

Namespace: `Poincare4D.BoundaryCompatibleSeed`.

The public theorem `exists_boundary_compatible_seed` takes a smooth T2
second-countable four-manifold P, an actual open U in P, a globally smooth
proper `f : W U → ℝ`, and smooth functions `fBottom : P → ℝ` and
`fTop : U → ℝ`. Its only approximation assumptions are the pointwise global
end bounds

```text
dist (fBottom p) (f (bottom U p)) < 1,
dist (fTop u) (f (top U u)) < 1.
```

It constructs one `g : W U → ℝ` with:

- global native C∞ smoothness and actual global `IsProperMap g`;
- `dist (g z) (f z) < 2` at every point of this same W;
- genuine disjoint open sets NB/NT containing the two complete end ranges;
- `g z = fBottom z.val.1 + height U z` throughout NB;
- base membership `z.val.1 ∈ U` throughout NT and
  `g z = fTop ⟨z.val.1,hp⟩ + (1-height U z)` there;
- exact whole-function equations `g ∘ bottom U = fBottom` and
  `g ∘ top U = fTop`.

The last top formula is encoded by `topForm`, a total function defined by that
literal expression when the base is in U and by zero otherwise. The theorem
also outputs base membership on NT, so its formula does not rely on the
arbitrary off-domain value. The public `height` is the original interval
coordinate, and `bottomForm` is the literal bottom product expression.

The end types follow the existing model: **bottom has domain P; top has domain
U**. The original instruction's reversed f0/f1 labels were corrected with the
root's agreement; the model itself was not altered.

No Boundaryless hypothesis on W, extension certificate, collar, global Morse
function, or desired absence of critical points is an input. The ordinary
second-countability assumption is available for the original puncture from
the accepted original-hypotheses topology results. Local compactness, sigma
compactness, and normality of W are derived inside the proof.

## Constructed geometry

The actual allowed regions are

```text
VB = {z | height z < 1/4 and dist (bottomForm fBottom z) (f z) < 2},
VT = {z | base z ∈ U and dist (topForm fTop z) (f z) < 2
          and 3/4 < height z}.
```

They are proved open and disjoint. The original end ranges are proved closed
by their exact height-zero/height-one descriptions. The assumed end estimates
show those complete ranges lie in VB/VT. Thus no uniform collar width on a
noncompact end is assumed.

Native smooth Urysohn functions χB/χT are constructed, equal to one on genuine
open neighborhoods of the complete ends, bounded between zero and one, with
tsupport inside VB/VT. The actual global formula is

```text
g = f + χB * (bottomForm fBottom - f) + χT * (topForm fTop - f).
```

The top form is proved smooth on its genuine base-U open domain by a smooth
projection into U. The top correction is globally smooth by the tsupport
criterion: every point of its tsupport lies inside that domain. This is the
actual zero extension, rather than a supplied extension oracle. Disjointness
means at most one correction is nonzero at each point, giving the global
strict error bound 2. Properness follows by placing each compact-target
preimage inside `f⁻¹ closedBall(0,2+r)` and using closedness and continuity.
This controls all escaping sequences in W, including the deleted top rim;
the inclusion of all W into its ambient product is never asserted proper.

## Verification

- Official Lean 4.35.0, fresh own complete source: exit 0, empty diagnostics.
- Kernel-owned declaration census: 7 public declarations, including the two
  generated local cap atlas instances. All 7 public axiom queries use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Actual recursive header closure: 5,597 sources including implicit Init.
  All source hashes, 47,269 selected old cache/loader-sidecar artifact hashes,
  and 41 configuration/review controls are unchanged before/after.
- Earlier accepted research objects and pinned normal library objects are
  reused read-only, not rebuilt. No author-object fallback or new library
  compilation is used. The normal full Mathlib cache precedes old namespace
  overlays so the newly imported native Icc module resolves completely.
- Main evidence: `evidence/verification.json`; exact source freeze:
  `source-freeze.json`; environment: `environment.json`.
- Source SHA256:
  `47de4b33c0d33f64882d344dfc08c5af60be14ec70e6569669d9bf34c25e8824`.
- Author gate session `89125` completed exit 0; no compilation remains live.

The object in `evidence/objects/BoundaryCompatibleSeed.olean` was freshly
compiled for this gate. The ordinary development object in `objects/` also
exists. This is author evidence; root has taken independent review.

## Next consumer and exact scope

The root will consume the same U/W and end functions from the independently
reviewed `Poincare4D.GlobalProperMorse.exists_actual_both_end_morse_approximations`
from `ActualEndMorse.lean`, apply
this theorem once, then combine it with the separate actual product-form
noncriticality result and the accepted boundary-preserving global Morse
producer. This file does not reselect the cap or reconstruct its end-control
package. It does not itself prove noncriticality in NB/NT: the root assigned
that derivative calculation to `proper_vertical_morse` to avoid duplicate
work. The present producer's exact neighborhood formulas are its inputs.

No original smoothing theorem, handle decomposition/cancellation, Casson/DET,
proper product theorem, or original Poincare conclusion is claimed here.
