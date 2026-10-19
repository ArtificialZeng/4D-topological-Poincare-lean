# End-local rounding: actual geometric producer checkpoints

Four new proof modules construct a concrete local comparison family for an
original end Morse chart with the original **linear physical inward coordinate**.
This is substantive local geometry. The finite global patch and the initial
whole-sublevel/quotient identification remain unproved.

## Explicit family and proven properties

Write N(y) for the original Morse normal form, A(y) for the existing four-
dimensional `modelAttachedFunction`, and ρ(y)=`morseNorm n y`. Define

```
R(y,t) = A(y) + t + (N(y)+ε−A(y)) *
  smoothTransition ((ρ(y)^2+2*t−R₀^2)/(R₁^2−R₀^2))
F_s(y,t) = (1−s)*(R(y,t)−c) + s*(N(y)+t−c−ε).
```

These are `endRounded` / `endFamily`. No square-root recharting or replacement
smooth structure is used; t is physical inward height.

* At t=0, `endFamily_boundary` is exactly the existing four-dimensional
  `modelSublevelFamily`, so `endFamily_boundary_regular` proves boundary
  zero-strip regularity for every s∈[0,1] from the actual existing numerical
  rounding hypotheses. It invokes the proved reference regularity theorem,
  not a caller-supplied regular-family certificate.
* Its inward derivative is explicitly `1+2*(1−s)*(N+ε−A)*σ`, with σ the radial
  transition slope divided by `R₁²−R₀²`. The proved smooth-cap lower bound gives
  `N+ε−A≥−δ/2`, and the proved transition slope bound gives `0≤σ≤40/den`.
  Therefore `40*δ<den` gives strict positivity. Theorems
  `endFamily_hasDerivAt_time`, `endFamily_time_coefficient_pos` and
  `endFamily_ambient_regular` prove these claims; ambient regularity holds
  throughout the model, not merely in the thin strip.
* `contDiff_jointEndFamily` proves joint C∞ dependence on s,y,t.
* If `ρ²+2t≥R₁²`, `endFamily_outside` is **exactly** the original shifted
  comparison function `N+t−c+ε*(1−2s)`. In particular s=1 is the original
  upper function `N+t−c−ε` everywhere.
* On the actual physical inward half-space t≥0, the correction has compact
  support (`endFamily_compact_correction`), inside the actual compact ellipsoid
  `0≤t ∧ ρ²+2t≤R₁²`. This region is bounded in both the original base and normal
  coordinate. No compact-support certificate is assumed.

## Original-chart and original-function correspondence

`EndChartTransfer` uses the **same original** `MorseChart D.χ`, not another
chart chosen for convenience. `chartEndFamily` is the actual pullback along its
inverse and linear inward coordinate. The chart's stored smoothness and inverse
laws prove local C∞, ambient regularity, boundary-strip regularity for all s,
and the exact outside formula with the original function f.

That transfer currently has domain X×ℝ with the original I×self model. The
restriction to the actual capped cylinder's Icc/half-space atlas is a distinct
remaining adapter, not silently identified by a change of smooth structure.

`ActualEndBoxFamily` then uses the **original closed base handle and the original
inward-time extent**. Its terminal formulas are exactly

```
bottom_boxFamily_one:
  boxFamily (B.D p) (B.e p) ... 1 q
    = g (bottomHalf U (closedHandle (B.D p)) (B.e p) q) − f₀ p − ε
top_boxFamily_one:
  boxFamily (T.D p) (T.e p) ... 1 q
    = g (topHalf U (closedHandle (T.D p)) (T.e p) q) − f₁ p − ε.
```

These connect the family to the literal original g, original boxes and every
original parameter. They do not replace g by a similarly named model.

## Precise next missing producer

1. Put each actual compact ellipsoidal support inside its original selected
   base/inward box (choose common lower height and local radii using the
   original positive chart and inward extents). Restrict the proved smooth
   family to the actual capped Icc atlas and glue the finite disjoint supports,
   using existing all-stratum complement regularity off the cells.
2. Prove the **whole** s=0 sublevel is homeomorphic to the already constructed
   same-cut lower-plus-all-half-cells union, with the correct newly attached
   end traces and original deep fixedness. This is still missing; local
   zero-strip regularity does not imply it. A natural model proof restricts the
   existing full-Morse rounding maps to a positive extra coordinate, but their
   sign/half-space compatibility and the exact positive-cell parameter
   comparison have not been formalized here.
3. Once that geometric family and tangent-ends normalized field are available,
   reuse the existing `NativeClusterSuspension` / `ProductCompleteness`
   machinery. Do not rebuild global ODE theory or assume a descent field
   through an original critical point.

Sources: the original `modelAttachedFunction`, `modelRoundedFunction`,
`modelSublevelFamily_notCritical_of_strip`, `smoothCap_ge_sub_two_mul_eps`,
`smoothTransition_deriv_nonneg` and slope ≤40 estimates in the reference
`Morse/Attachment/ModelCell.lean` and `ModelHandle.lean`; `MorseChart`'s original
stored smooth chart/inverse fields; original bottom/top formulas in
`JointHandleSeparation.lean`. The new physical inward extension is explicitly
proved here and is not attributed to a nonexistent named reference lemma.
The ultimate proper-product consumer remains Freedman (1982), §10/Theorem 10.3.

Official Lean 4.35.0 source-bound command/axiom/safety receipts are in
`verification.json` and `build/`. All previous failed scoped compiler attempts
are retained. Only standard three axioms are allowed. Independent semantic
acceptance and whole-upper comparison are not claimed; original Poincaré,
DET and global proper cancellation remain unproved.
