# Exact local-inverse claim and evidence

## Frozen claim

For the literal canonical `BoundaryPeriodicOutside.gamma`, for every `u : Real`, the real Fréchet derivative at `(1/2,u)` sends `(a,b)` to

```
((-3+(9/8)*sin(u/2))*a) + I*((deriv height u)*b).
```

The computed product of these matrix diagonal entries is at least `15/256`, and the derivative is bijective. Consequently the strict inverse-function theorem produces an actual open partial homeomorphism with forward map exactly gamma, around every such point. No injectivity, local inverse, chart recognition, standard disk, or tameness assumption is present.

## Proof structure

The longitudinal partials are differentiated from the literal polynomial/trigonometric formulas for `gammaX` and `gammaY`. The transverse partials use the proved equality `gamma (1/2) u = I*height u` and the already compiled actual height derivative. The two columns of the full Fréchet derivative are identified by derivative uniqueness after composing the true derivative with the two coordinate lines. Real linearity gives the whole derivative formula. Elementary sine bounds make both entries nonzero, and the equality of the two finite real dimensions turns injectivity into surjectivity. The continuous linear equivalence is the computed actual derivative itself; the inverse-function chart is then constructed directly from `HasStrictFDerivAt`.

## Exact scope

The parameter range is all real `u`, stronger than needed for the original closed transverse disk. The target is the complex plane of the actual formula. Physical membership of a whole three-dimensional seam, the roof reading, phase recovery, compact exclusion, and the exact neighborhood of the entire dumbbell union remain separate consumers. The present planar positive determinant is in `(s,u)` coordinates, not in the later `(tau,u)` reparameterization. No claim of ambient local flatness, global marked standardness, preferred framing, or the original theorem follows from this batch alone.

## Reproducibility

The frozen source SHA256 is in `source-freeze.json`. `direct-check.log` records the initial complete official check. The author fresh source rebuild, every public axiom query and full dependency hash comparison are recorded in `evidence/verification.json`, with exact commands and environment. The author gate is not independent mathematical review.
